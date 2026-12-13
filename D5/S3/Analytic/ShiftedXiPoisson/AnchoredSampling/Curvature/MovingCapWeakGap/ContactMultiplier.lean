/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactMultiplier
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactMultiplier
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Contact multiplier at minimizing depths and local value sensitivity to the affine constraint. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactDisplacement
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv

/-! The contact multiplier and fixed-profile value sensitivity. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactMultiplier

open Set Filter Topology Asymptotics
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapWeakGap FixedCapAnchorRadial SignedDirectionGain WeightedCappedLimit QuarticDepthInfima
open JointDirectionReduction MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactDeficit MovingCapWeakGap.ContactDisplacement

noncomputable section

private theorem support_at_convex_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {L : E →L[ℝ] ℝ} {B : Set E} {z x : E}
    (hConvex : ConvexOn ℝ B F) (hz : z ∈ B) (hx : x ∈ B)
    (hDiff : HasFDerivAt F L z) :
    F z + L (x-z) ≤ F x := by
  let j : ℝ →ᵃ[ℝ] E := AffineMap.lineMap z x
  have hDeriv : HasDerivAt (F ∘ j) (L (x-z)) 0 := by
    have hDiff' : HasFDerivAt F L (j 0) := by simpa [j] using hDiff
    exact hDiff'.comp_hasDerivAt 0 AffineMap.hasDerivAt_lineMap
  have h0 : (0:ℝ) ∈ j ⁻¹' B := by simpa [j] using hz
  have h1 : (1:ℝ) ∈ j ⁻¹' B := by simpa [j] using hx
  have hSlope := (hConvex.comp_affineMap j).le_slope_of_hasDerivAt h0 h1 zero_lt_one hDeriv
  have hSub : L (x-z) ≤ F x - F z := by simpa [slope_def_field, j] using hSlope
  linarith only [hSub]

private theorem local_affine_constraint_envelope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {normal : E →L[ℝ] ℝ}
    {z e : E} {B : Set E} (hB : B ∈ 𝓝 z) (he : normal e = 1)
    (hz : normal z ≤ 0) {μ : ℝ} (hμ : 0 ≤ μ) (hComp : μ * normal z = 0)
    (hDiff : HasFDerivAt F ((-μ) • normal) z)
    (hSupport : ∀ x ∈ B, F z - μ * (normal x - normal z) ≤ F x) :
    let V (u : ℝ) := sInf (F '' (B ∩ {x | normal x ≤ u}))
    V 0 = F z ∧ HasDerivAt V (-μ) 0 := by
  let S (u : ℝ) := F '' (B ∩ {x | normal x ≤ u})
  intro V
  let P (u : ℝ) := z + u • e
  have hLow (u : ℝ) {y : ℝ} (hy : y ∈ S u) : F z - μ*u ≤ y := by
    obtain ⟨x,hx,rfl⟩ := hy
    have hm := mul_le_mul_of_nonneg_left (show normal x ≤ u from hx.2) hμ
    have hS := hSupport x hx.1
    rw [mul_sub,hComp,sub_zero] at hS
    linarith only [hm,hS]
  have hBdd (u : ℝ) : BddBelow (S u) := ⟨F z - μ*u,fun _ y => hLow u y⟩
  have hzImg : F z ∈ S 0 := ⟨z,⟨mem_of_mem_nhds hB,hz⟩,rfl⟩
  have hV0 : V 0 = F z :=
    le_antisymm (csInf_le (hBdd 0) hzImg) (by simpa using le_csInf ⟨_,hzImg⟩ (fun _ h => hLow 0 h))
  have hTranslate : HasDerivAt P e 0 := by
    unfold P
    simpa using (((hasDerivAt_id (𝕜 := ℝ) 0).smul_const e).const_add z)
  have hFder : HasDerivAt (F ∘ P) (-μ) 0 := by
    have hD : HasFDerivAt F ((-μ) • normal) (P 0) := by simpa [P] using hDiff
    simpa [he] using hD.comp_hasDerivAt 0 hTranslate
  have hIn : ∀ᶠ u in 𝓝 (0 : ℝ), F (P u) ∈ S u := by
    have hP : Tendsto P (𝓝 0) (𝓝 z) := by simpa [P] using hTranslate.continuousAt.tendsto
    filter_upwards [hP.eventually hB] with u hu
    refine ⟨P u,⟨hu,?_⟩,rfl⟩
    change normal (z + u • e) ≤ u
    simpa [he] using add_le_add_right hz u
  refine ⟨hV0, ?_⟩
  apply HasDerivAt.of_isLittleO
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have hErr := hFder.isLittleO.bound hε
  filter_upwards [hErr,hIn] with u hErr hIn
  have hLower : F z - μ*u ≤ V u := le_csInf ⟨_,hIn⟩ (fun _ h => hLow u h)
  have hUpper : V u ≤ F (P u) := csInf_le (hBdd u) hIn
  change ‖V u - V 0 - (u - 0) • (-μ)‖ ≤ ε * ‖u - 0‖
  rw [hV0, Real.norm_eq_abs,abs_of_nonneg (by rw [sub_zero,smul_eq_mul]; nlinarith only [hLower])]
  calc
    V u - F z - (u-0) • (-μ) ≤ ‖F (P u) - F z - (u-0) • (-μ)‖ := by
      exact (sub_le_sub_right (sub_le_sub_right hUpper _) _).trans (le_abs_self _)
    _ ≤ _ := by simpa [Function.comp_def,P] using hErr

private theorem tangent_gradient {f : ℝ × ℝ → ℝ} {L : (ℝ × ℝ) →L[ℝ] ℝ}
    {x : ℝ × ℝ} {R : ℝ}
    (hR : 0 < R) (hx : x.1 ≤ x.2) (hDiff : HasFDerivAt f L x)
    (hMin : IsLocalMinOn f (Metric.ball x R ∩ {z | z.1 ≤ z.2}) x) :
    0 ≤ L (0, 1) ∧ L (1, 0) = -L (0, 1) := by
  have hcone (v : ℝ × ℝ) (hv : v.1 ≤ v.2) :
      v ∈ posTangentConeAt (Metric.ball x R ∩ {z : ℝ × ℝ | z.1 ≤ z.2}) x := by
    apply mem_posTangentConeAt_of_frequently_mem
    apply Filter.Eventually.frequently
    have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ Metric.ball x R := by
      have h : ContinuousAt (fun t : ℝ => x + t • v) 0 := by fun_prop
      have h' : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
        simpa using h.tendsto.mono_left nhdsWithin_le_nhds
      exact h'.eventually (Metric.ball_mem_nhds x hR)
    filter_upwards [hnear, self_mem_nhdsWithin] with t ht hpos
    refine ⟨ht, ?_⟩
    change x.1 + t * v.1 ≤ x.2 + t * v.2
    exact add_le_add hx (mul_le_mul_of_nonneg_left hv (le_of_lt hpos))
  have hq : 0 ≤ L (0, 1) :=
    hMin.hasFDerivWithinAt_nonneg hDiff.hasFDerivWithinAt (hcone (0, 1) (by norm_num))
  have hsum : L (1, 1) = 0 := hMin.hasFDerivWithinAt_eq_zero hDiff.hasFDerivWithinAt
    (hcone (1, 1) le_rfl) (hcone (-(1, 1)) (by change -(1 : ℝ) ≤ -1; rfl))
  have hsplit : ((1, 1) : ℝ × ℝ) = (1, 0) + (0, 1) := by norm_num [Prod.ext_iff]
  rw [hsplit, map_add] at hsum
  exact ⟨hq, eq_neg_of_add_eq_zero_left hsum⟩

private theorem halfspace_first_order_law {f : ℝ × ℝ → ℝ} {L : (ℝ × ℝ) →L[ℝ] ℝ} {x o : ℝ × ℝ} {R : ℝ}
    (hx : x ∈ Metric.ball o R) (hFeasible : x.1 ≤ x.2) (hDiff : HasFDerivAt f L x)
    (hMin : IsMinOn f (Metric.ball o R ∩ {z | z.1 ≤ z.2}) x) :
    let μ := L (0,1)
    let normal := ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ
    0 ≤ μ ∧ μ * normal x = 0 ∧ L = (-μ) • normal := by
  intro μ normal
  have hball : Metric.ball o R ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds hx
  obtain ⟨r, hr, hrSub⟩ := Metric.mem_nhds_iff.mp hball
  have hm := hMin.isLocalMinOn.mono (inter_subset_inter_left _ hrSub)
  obtain ⟨hμ,hEq⟩ := tangent_gradient hr hFeasible hDiff hm
  refine ⟨hμ,?_,?_⟩
  · rcases lt_or_eq_of_le hFeasible with hlt | heq
    · have hHalf : {z : ℝ × ℝ | z.1 ≤ z.2} ∈ 𝓝 x := by
        apply Filter.mem_of_superset ((isOpen_lt continuous_fst continuous_snd).mem_nhds hlt)
        exact fun a (h : a.1 < a.2) => show a.1 ≤ a.2 from le_of_lt h
      have hLM := hMin.isLocalMinOn.isLocalMin (inter_mem hball hHalf)
      have hL : L = 0 := hDiff.fderiv.symm.trans hLM.fderiv_eq_zero
      simp [μ,hL]
    · simp [normal,heq]
  · apply ContinuousLinearMap.ext
    intro z
    have hz : z = z.1 • ((1,0) : ℝ × ℝ) + z.2 • (0,1) := by ext <;> simp
    have hL : L z = z.1 * L (1,0) + z.2 * L (0,1) := by
      calc
        L z = L (z.1 • ((1,0) : ℝ × ℝ) + z.2 • (0,1)) := congrArg L hz
        _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hL,hEq]
    change z.1 * (-L (0,1)) + z.2 * L (0,1) = (-L (0,1)) * (z.1-z.2)
    ring

private theorem moving_profile_local_convexity {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)) :
    ∃ R > 0, ∀ p ∈ Metric.ball ((0,k) : ℝ × ℝ) R,
      let F (z : ℝ × ℝ) := movingJointProfile rho (p.1,p.2,z)
      StrictConvexOn ℝ (Metric.ball (k,k) R) F ∧
        ∀ z ∈ Metric.ball (k,k) R, ContDiffAt ℝ 2 F z := by
  obtain ⟨hρ,hA,_,hD,hkPos,hScale,_⟩ := moving_stationary_branch hRoot hk
  let u : (ℝ × ℝ) × (ℝ × ℝ) := ((0,k),(k,k))
  let F (p x : ℝ × ℝ) := movingJointProfile rho (p.1,p.2,x)
  let lift (v : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ × ℝ × ℝ := (v.1.1,v.1.2,v.2)
  have hLift : ContDiffAt ℝ 3 lift u := by unfold lift; fun_prop
  have hSmooth : ContDiffAt ℝ 3 (fun v : (ℝ × ℝ) × (ℝ × ℝ) => F v.1 v.2) u :=
    (show ContDiffAt ℝ 3 (movingJointProfile rho ∘ lift) u from
      ((moving_joint_profile_smooth (w := k) (q := k) hρ hkPos.ne').1.comp u hLift))
  have hHess := moving_hessian_eventually_positive hρ hkPos hScale hA hD
  obtain ⟨R,hR,hBox⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hSmooth.eventually (by norm_num)).and hHess)
  use R, hR
  intro p hp
  have hAt (z : ℝ × ℝ) (hz : z ∈ Metric.ball (k,k) R) :
      ContDiffAt ℝ 2 (F p) z ∧
        ∀ d : ℝ × ℝ, d ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (F p)) z d d := by
    have hb : (p,z) ∈ Metric.ball u R := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp hp) (Metric.mem_ball.mp hz)
    have h := hBox (p,z) hb
    exact ⟨(h.1.comp z (by fun_prop : ContDiffAt ℝ 3 (fun y => (p,y)) z)).of_le (by norm_num),h.2⟩
  exact ⟨strictConvexOn_of_pos_second (convex_ball _ _) (fun z hz => (hAt z hz).1)
    (fun z hz => (hAt z hz).2), fun z hz => (hAt z hz).1⟩

set_option maxHeartbeats 1000000 in
private theorem moving_profile_perturbation {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)) :
    let H (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      lineHessian (normalizeCost 1 0 (p.1^5) (capAt rho p)) y.1 y.2
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    let F (p z : ℝ × ℝ) := movingJointProfile rho (p.1,p.2,z)
    ∃ R > 0, ∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
      ∀ y ∈ cappedUnitDirections, H p y = Q p →
        let z := scaledDepth p.1 y.1
        let μ := (movingGradient rho (p,z)).2
        let V (u : ℝ) := sInf (F p '' (Metric.ball (k,k) R ∩
          {x : ℝ × ℝ | x.1-x.2 ≤ u}))
        0 ≤ μ ∧ μ * (z.1-z.2) = 0 ∧ (movingGradient rho (p,z)).1 = -μ ∧
          V 0 = F p z ∧ HasDerivAt V (-μ) 0 := by
  intro H Q F
  obtain ⟨S,hS,hConv⟩ := moving_profile_local_convexity hRoot hk
  obtain ⟨R₀,hR₀,hRed⟩ := moving_reduced_minimizer hRoot hk
  let R := min S R₀
  have hR : 0 < R := lt_min hS hR₀
  have hRS : R ≤ S := min_le_left _ _
  have hRR : R ≤ R₀ := min_le_right _ _
  refine ⟨R,hR,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0,k) hS,hRed R ⟨hR,hRR⟩] with p hp hpRed
  intro ht y hy hyQ z μ V
  obtain ⟨hz,_,hMin⟩ := hpRed ht y hy hyQ
  obtain ⟨hStrict,hSmooth⟩ := hConv p hp
  let B := Metric.ball ((k,k) : ℝ × ℝ) R
  let L := fderiv ℝ (F p) z
  let normal := ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ
  have hDiff : HasFDerivAt (F p) L z :=
    ((hSmooth z (Metric.ball_subset_ball hRS hz.1)).differentiableAt (by norm_num)).hasFDerivAt
  obtain ⟨hμ,hComp,hL⟩ := halfspace_first_order_law hz.1 hz.2 hDiff hMin
  change 0 ≤ μ at hμ
  change μ * normal z = 0 at hComp
  change L = (-μ) • normal at hL
  have hConvex : ConvexOn ℝ B (F p) :=
    hStrict.convexOn.subset (Metric.ball_subset_ball hRS) (convex_ball _ _)
  have hSupport (x : ℝ × ℝ) (hx : x ∈ B) : F p z - μ*(normal x-normal z) ≤ F p x := by
    have h := support_at_convex_point hConvex hz.1 hx hDiff
    rw [hL,smul_apply,map_sub,smul_eq_mul] at h
    linarith only [h]
  have hShift := local_affine_constraint_envelope
    (e := (1,0)) (normal := normal) (Metric.isOpen_ball.mem_nhds hz.1) (by change (1 : ℝ)-0 = 1; norm_num)
    (sub_nonpos.mpr hz.2) hμ hComp (hL ▸ hDiff) hSupport
  refine ⟨hμ,hComp,?_,hShift⟩
  change L (1,0) = -μ
  rw [hL]
  change (-μ)*((1 : ℝ)-0) = -μ
  ring

private theorem uniform_gradient_linearization {P E G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : P × E → G} {p₀ : P} {x₀ : E} (hg : ContDiffAt ℝ 1 g (p₀, x₀))
    {ε : ℝ} (hε : 0 < ε) :
    let L := fderiv ℝ g (p₀, x₀) ∘L ContinuousLinearMap.inr ℝ P E
    ∃ R > 0, ∀ p ∈ Metric.ball p₀ R, ∀ x ∈ Metric.ball x₀ R, ∀ y ∈ Metric.ball x₀ R,
      ‖g (p, y) - g (p, x) - L (y-x)‖ ≤ ε*‖y-x‖ := by
  intro L
  have hCont : ContinuousAt (fderiv ℝ g) (p₀, x₀) :=
    (hg.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hNear : ∀ᶠ z in 𝓝 (p₀,x₀), DifferentiableAt ℝ g z ∧
      ‖fderiv ℝ g z - fderiv ℝ g (p₀,x₀)‖ ≤ ε := by
    have hDiff : ∀ᶠ z in 𝓝 (p₀,x₀), ContDiffAt ℝ 1 g z := hg.eventually (by norm_num)
    have hClose := hCont (Metric.ball_mem_nhds (fderiv ℝ g (p₀,x₀)) hε)
    filter_upwards [hDiff, hClose] with z hz hb
    change fderiv ℝ g z ∈ Metric.ball (fderiv ℝ g (p₀,x₀)) ε at hb
    rw [Metric.mem_ball, dist_eq_norm] at hb
    exact ⟨hz.differentiableAt (by norm_num), hb.le⟩
  obtain ⟨R, hR, hRsub⟩ := Metric.mem_nhds_iff.mp hNear
  use R, hR
  intro p hp x hx y hy
  let i := ContinuousLinearMap.inr ℝ P E
  have hD (z : E) (hz : z ∈ Metric.ball x₀ R) :
      HasFDerivAt (fun w => g (p,w)) (fderiv ℝ g (p,z) ∘L i) z := by
    have hBall : (p,z) ∈ Metric.ball (p₀,x₀) R := by
      simpa only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] using And.intro hp hz
    have hPair : HasFDerivAt (fun w : E => (p,w)) i z := by
      have hi : i = (0 : E →L[ℝ] P).prod (ContinuousLinearMap.id ℝ E) := by ext w <;> rfl
      rw [hi]
      exact (hasFDerivAt_const p z).prodMk (hasFDerivAt_id z)
    exact (hRsub hBall).1.hasFDerivAt.comp z hPair
  have hBound (z : E) (hz : z ∈ Metric.ball x₀ R) :
      ‖fderiv ℝ g (p,z) ∘L i - L‖ ≤ ε := by
    have hBall : (p,z) ∈ Metric.ball (p₀,x₀) R := by
      simpa only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] using And.intro hp hz
    change ‖fderiv ℝ g (p,z) ∘L i - fderiv ℝ g (p₀,x₀) ∘L i‖ ≤ ε
    rw [← ContinuousLinearMap.sub_comp]
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inr_le_one ℝ P E) (norm_nonneg _)).trans
      (by simpa using (hRsub hBall).2)
  exact (convex_ball x₀ R).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => (hD z hz).hasFDerivWithinAt) hBound hx hy

private theorem scalar_projection_coefficient {A D d ε δ : ℝ} (hA : 0 < A) (hD : 0 < D)
    (hd : 0 ≤ d) (hδ : 0 ≤ δ) {e : ℝ × ℝ} {μ : ℝ}
    (hProjection : ‖e - d • (-(D / (A + D)), A / (A + D))‖ ≤ ε * d)
    (hGradient : |μ - 2*D*e.2| ≤ δ * ‖e‖) :
    |μ - (2*A*D/(A+D))*d| ≤ (δ*(ε+1) + 2*D*ε)*d := by
  let b : ℝ × ℝ := (-(D / (A + D)), A / (A + D))
  have hAD : 0 < A+D := add_pos hA hD
  have hb : ‖b‖ ≤ 1 := by
    change max ‖-(D / (A+D))‖ ‖A / (A+D)‖ ≤ 1
    simp only [norm_neg, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hD.le hAD.le),
      abs_of_nonneg (div_nonneg hA.le hAD.le), max_le_iff]
    constructor <;> apply (div_le_one₀ hAD).2 <;> linarith
  have he : ‖e‖ ≤ (ε+1)*d := by
    calc
      ‖e‖ ≤ ‖e-d • b‖ + ‖d • b‖ := by simpa [add_comm] using norm_le_insert' e (d • b)
      _ ≤ ε*d + d*1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hd]
        exact add_le_add hProjection (mul_le_mul_of_nonneg_left hb hd)
      _ = (ε+1)*d := by ring
  have h2 : |e.2-d*(A/(A+D))| ≤ ε*d :=
    (norm_snd_le (e-d • b)).trans hProjection
  have hTerm : |2*D*e.2-(2*A*D/(A+D))*d| ≤ (2*D)*(ε*d) := by
    rw [show 2*D*e.2-(2*A*D/(A+D))*d = (2*D)*(e.2-d*(A/(A+D))) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2*D)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  calc
    |μ-(2*A*D/(A+D))*d| ≤ |μ-2*D*e.2| + |2*D*e.2-(2*A*D/(A+D))*d| := by
      exact abs_sub_le _ _ _
    _ ≤ δ*((ε+1)*d) + (2*D)*(ε*d) :=
      add_le_add (hGradient.trans (mul_le_mul_of_nonneg_left he hδ)) hTerm
    _ = (δ*(ε+1) + 2*D*ε)*d := by ring

set_option maxHeartbeats 1000000 in
/-- The multiplier at attained minimizing depths and the derivative under a fixed-profile relaxation. -/
theorem moving_cap_contact_multiplier :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (c, w, x, d) := input
      lineHessian (normalizeCost 1 0 w c) x d
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := 5 * anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let H (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (rho/(1-p.1*p.2),p.1^5,y.1,y.2)
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    let F (p z : ℝ × ℝ) := movingJointProfile rho (p.1,p.2,z)
    ∃ (W : ℝ → ℝ) (R : ℝ), 0 < R ∧ W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧
      (∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
        ∃ y ∈ cappedUnitDirections, H p y = Q p ∧
          ∀ z ∈ cappedUnitDirections, H p z = Q p → z.1 = y.1 ∧ (z.1.2 = 1 ↔ p.2 ≤ W p.1)) ∧
      ∀ η > 0, ∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
        ∀ y ∈ cappedUnitDirections, H p y = Q p →
          let z := scaledDepth p.1 y.1
          let d := max 0 (W p.1 - p.2)
          let μ := (movingGradient rho (p,z)).2
          let V (u : ℝ) := sInf (F p '' (Metric.ball (k,k) R ∩
            {x : ℝ × ℝ | x.1-x.2 ≤ u}))
          0 ≤ μ ∧ μ * (z.1-z.2) = 0 ∧ (movingGradient rho (p,z)).1 = -μ ∧
            |μ - (2*A*D/(A+D))*d| ≤ η*d ∧ V 0 = F p z ∧ HasDerivAt V (-μ) 0 := by
  intro readH rho hRoot A D k H Q F
  obtain ⟨hrho,hA,_,hD,hk,_,hJac,_,_⟩ := moving_stationary_branch hRoot (k := k) rfl
  have hAp : 0 < A := by dsimp [A]; positivity
  obtain ⟨s, hs0, hs, hUnique, W, hW0, hWD, _, hOpt, hDisp, _⟩ :=
    moving_cap_contact_displacement hRoot
  have hSgraph : Tendsto (fun p : ℝ × ℝ => (p,s p)) (𝓝 (0,k)) (𝓝 ((0,k),(k,k))) := by
    have ht : Tendsto s (𝓝 (0,k)) (𝓝 (k,k)) := hs0 ▸ hs.continuousAt.tendsto
    exact tendsto_id.prodMk_nhds ht
  have hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,s p) = 0 :=
    (hSgraph.eventually hUnique).mono fun _ h => h.mpr rfl
  obtain ⟨S, hS, hPerturb⟩ := moving_profile_perturbation hRoot (k := k) rfl
  refine ⟨W,S,hS,hW0,hWD,hOpt,?_⟩
  intro η hη
  let a := min 1 (η / (4*(D+1)))
  let δ := η / 4
  have ha : 0 < a := lt_min zero_lt_one (div_pos hη (by positivity))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsum : δ*(a+1) + 2*D*a ≤ η := by
    have ha1 : a ≤ 1 := min_le_left _ _
    have hDa : a * (4*(D+1)) ≤ η :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (show 0 ≤ 4*(D+1) by positivity)).trans_eq
        (div_mul_cancel₀ _ (by positivity))
    have hδ' : δ*(a+1) ≤ η/2 := by
      dsimp [δ]
      nlinarith only [mul_le_mul_of_nonneg_left ha1 hη.le]
    nlinarith only [hDa,hδ',ha.le]
  have hg : ContDiffAt ℝ 1 (movingGradient rho) ((0,k),(k,k)) :=
    (moving_gradient_smooth (w := k) (q := k) hrho hk.ne').of_le (by norm_num)
  obtain ⟨R,hR,hLinear⟩ := uniform_gradient_linearization hg hδ
  obtain ⟨R₀,hR₀,hReduced⟩ := moving_reduced_minimizer hRoot (k := k) rfl
  let r := min R R₀
  have hr : r ∈ Ioc (0 : ℝ) R₀ := ⟨lt_min hR hR₀,min_le_right _ _⟩
  have hrR : r ≤ R := min_le_left _ _
  have hSball : ∀ᶠ p in 𝓝 (0,k), s p ∈ Metric.ball (k,k) R :=
    (hs0 ▸ hs.continuousAt.tendsto).eventually (Metric.ball_mem_nhds _ hR)
  filter_upwards [Metric.ball_mem_nhds (0,k) hR, hSball, hStat, hReduced r hr, hDisp a ha, hPerturb]
    with p hp hsBall hsStat hRed hDsp hPert
  intro ht y hy hyQ z d μ V
  obtain ⟨hμ, hComp, hFirst, hV0, hDerivative⟩ := hPert ht y hy hyQ
  refine ⟨hμ, hComp, hFirst, ?_, hV0, hDerivative⟩
  have hzBall : z ∈ Metric.ball (k,k) R := Metric.ball_subset_ball hrR (hRed ht y hy hyQ).1.1
  have hLine := hLinear p hp (s p) hsBall z hzBall
  rw [hsStat, sub_zero, hJac] at hLine
  have hLine2 : |(movingGradient rho (p,z)).2 - 2*D*(z-s p).2| ≤ δ*‖z-s p‖ := by
    have h2 := (norm_snd_le (movingGradient rho (p,z) - diagonalMap
      (10*anchorScaleCoefficient rho 1) (2*radialCoefficient rho rho 1) (z-s p))).trans hLine
    change |(movingGradient rho (p,z)).2 - 2*D*(z-s p).2| ≤ δ*‖z-s p‖ at h2
    exact h2
  have hVector : ‖(z-s p)-d • (-(D/(A+D)), A/(A+D))‖ ≤ a*d := by
    rw [← neg_div]
    exact hDsp ht y hy hyQ
  exact (scalar_projection_coefficient hAp hD (le_max_left _ _) hδ.le hVector hLine2).trans
    (mul_le_mul_of_nonneg_right hsum (le_max_left _ _))

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactMultiplier
