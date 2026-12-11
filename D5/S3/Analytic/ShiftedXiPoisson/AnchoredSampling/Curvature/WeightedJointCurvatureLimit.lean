/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedJointCurvatureLimit
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedJointCurvatureLimit
   mirror-E: none(waiver:noncomputational-analytic-limit)
   anchors: [mathlib/module/Mathlib.Analysis.SpecialFunctions.Pow.Real]
   utility: none
   digest: The joint cap and weak-gap limit has an additive cap correction. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedHessianCapExpansion
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeakOuterCurvatureLimit
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureAnchorCurvatureLimit

/-! Joint small-cap and weak-gap asymptotics of the optimal weighted curvature. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedHessianCapExpansion
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeakOuterCurvatureLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureAnchorCurvatureLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureOuterCurvatureLimit

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedJointCurvatureLimit

private theorem affine_inv_hasDerivAt (a x t : ℝ) (h : a + t * x ≠ 0) :
    HasDerivAt (fun r : ℝ => (a + r*x)⁻¹) (-x * ((a + t*x)⁻¹)^2) t := by
  have hA : HasDerivAt (fun r : ℝ => a + r*x) x t :=
    by simpa only [id, one_mul] using ((hasDerivAt_id t).mul_const x).const_add a
  convert hA.inv h using 1
  rw [div_eq_mul_inv, inv_pow]

private theorem affine_inv_second {a : ℝ} (ha : 0 < a) (x : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => (a + t*x)⁻¹) 0 = 2 * x^2 / a^3 := by
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, a + t*x ≠ 0 :=
    (show ContinuousAt (fun t : ℝ => a + t*x) 0 by fun_prop).eventually_ne (by simpa using ha.ne')
  have hFirst : deriv (fun t : ℝ => (a + t*x)⁻¹) =ᶠ[𝓝 0]
      (fun t => -x * ((a + t*x)⁻¹)^2) :=
    hNear.mono fun t ht => (affine_inv_hasDerivAt a x t ht).deriv
  have hSecond := (((affine_inv_hasDerivAt a x 0 (by simpa using ha.ne')).pow 2).const_mul (-x)).deriv
  simp only [Pi.pow_apply] at hSecond
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, hFirst.deriv_eq, hSecond]
  norm_num
  field_simp [ha.ne']

private theorem first_hessian_formula {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (d : ℝ × ℝ) :
    lineHessian (fun z => 1 / (2*z.1*z.2)) (u,v) d =
      d.1^2/(u^3*v) + d.1*d.2/(u^2*v^2) + d.2^2/(u*v^3) := by
  let f := fun t : ℝ => (u+t*d.1)⁻¹
  let g := fun t : ℝ => (v+t*d.2)⁻¹
  have hf : ContDiffAt ℝ 2 f 0 := by
    have h0 : u + (0:ℝ)*d.1 ≠ 0 := by simpa using hu.ne'
    dsimp only [f]
    fun_prop
  have hg : ContDiffAt ℝ 2 g 0 := by
    have h0 : v + (0:ℝ)*d.2 ≠ 0 := by simpa using hv.ne'
    dsimp only [g]
    fun_prop
  have hEq : (fun t : ℝ => 1/(2 * (t • d + (u,v)).1 * (t • d + (u,v)).2)) =
      (fun t => (1/2:ℝ) * (f*g) t) := by
    funext t
    change 1/(2*(t*d.1+u)*(t*d.2+v)) = (1/2) * (f t * g t)
    simp only [f, g, one_div, mul_inv_rev, add_comm _ u, add_comm _ v]
    ring
  unfold lineHessian
  rw [hEq, iteratedDeriv_const_mul_field, iteratedDeriv_mul hf hg]
  norm_num [Finset.sum_range_succ, iteratedDeriv_one, iteratedDeriv_zero]
  have hdF : deriv f 0 = -d.1 * (u⁻¹)^2 := by
    simpa [f] using (affine_inv_hasDerivAt u d.1 0 (by simpa using hu.ne')).deriv
  have hdG : deriv g 0 = -d.2 * (v⁻¹)^2 := by
    simpa [g] using (affine_inv_hasDerivAt v d.2 0 (by simpa using hv.ne')).deriv
  rw [hdF, hdG, affine_inv_second hu d.1, affine_inv_second hv d.2]
  simp only [f, g, zero_mul, add_zero]
  field_simp [hu.ne', hv.ne']
  ring

private theorem first_hessian_tendsto_antiDiagonal {I : Type*} {l : Filter I}
    {z d : I → ℝ × ℝ}
    (hZ : Tendsto z l (𝓝 (1,1)))
    (hD : Tendsto (fun t => (d t).1 + (d t).2) l (𝓝 0))
    (hUnit : ∀ᶠ t in l, euclideanSquare (d t) = 1) :
    Tendsto (fun t => lineHessian (fun z => 1/(2*z.1*z.2)) (z t) (d t)) l (𝓝 (1/2)) := by
  have hu : Tendsto (fun t => (z t).1) l (𝓝 1) := continuous_fst.continuousAt.tendsto.comp hZ
  have hv : Tendsto (fun t => (z t).2) l (𝓝 1) := continuous_snd.continuousAt.tendsto.comp hZ
  have hUp := hu.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1))
  have hVp := hv.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1))
  have hDen1 : Tendsto (fun t => ((z t).1 ^ 3 * (z t).2)⁻¹ - 1) l (𝓝 0) := by
    simpa using (((hu.pow 3).mul hv).inv₀ (by norm_num)).sub_const 1
  have hDen2 : Tendsto (fun t => ((z t).1 ^ 2 * (z t).2 ^ 2)⁻¹ - 1) l (𝓝 0) := by
    simpa using (((hu.pow 2).mul (hv.pow 2)).inv₀ (by norm_num)).sub_const 1
  have hDen3 : Tendsto (fun t => ((z t).1 * (z t).2 ^ 3)⁻¹ - 1) l (𝓝 0) := by
    simpa using ((hu.mul (hv.pow 3)).inv₀ (by norm_num)).sub_const 1
  have error1 := hDen1.abs
  have error2 := hDen2.abs
  have error3 := hDen3.abs
  rw [abs_zero] at error1 error2 error3
  have hErr := (error1.add error2).add error3
  rw [zero_add, add_zero] at hErr
  have hMain : Tendsto (fun t => (1 + ((d t).1 + (d t).2)^2)/2) l (𝓝 (1/2)) := by
    simpa using ((hD.pow 2).const_add 1).div_const 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [sub_zero] using hMain.sub hErr)
    (by simpa only [add_zero] using hMain.add hErr) ?_ ?_
  all_goals
    filter_upwards [hUnit, hUp, hVp] with t ht hu hv
    have hAbsU : |(d t).1 ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      change (d t).1^2 + (d t).2^2 = 1 at ht
      nlinarith only [ht, sq_nonneg (d t).2]
    have hAbsV : |(d t).2 ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      change (d t).1^2 + (d t).2^2 = 1 at ht
      nlinarith only [ht, sq_nonneg (d t).1]
    have hAbsUV : |(d t).1 * (d t).2| ≤ 1 := by
      apply abs_le.mpr
      change (d t).1^2 + (d t).2^2 = 1 at ht
      constructor <;> nlinarith only [ht, sq_nonneg ((d t).1 + (d t).2), sq_nonneg ((d t).1 - (d t).2)]
    let f := fun z : ℝ × ℝ => 1/(2*z.1*z.2)
    have hEq : lineHessian f (z t) (d t) - (1+((d t).1+(d t).2)^2)/2 =
        (d t).1^2 * (((z t).1^3*(z t).2)⁻¹ - 1) +
        ((d t).1*(d t).2) * (((z t).1^2*(z t).2^2)⁻¹ - 1) +
        (d t).2^2 * (((z t).1*(z t).2^3)⁻¹ - 1) := by
      change (d t).1^2 + (d t).2^2 = 1 at ht
      have hF : lineHessian f (z t) (d t) =
          (d t).1^2/((z t).1^3*(z t).2) + (d t).1*(d t).2/((z t).1^2*(z t).2^2) +
          (d t).2^2/((z t).1*(z t).2^3) := first_hessian_formula hu hv _
      rw [hF]
      simp only [div_eq_mul_inv]
      linear_combination (1/2:ℝ) * ht
    have hBound : |lineHessian f (z t) (d t) - (1+((d t).1+(d t).2)^2)/2| ≤
        |((z t).1^3*(z t).2)⁻¹ - 1| + |((z t).1^2*(z t).2^2)⁻¹ - 1| +
        |((z t).1*(z t).2^3)⁻¹ - 1| := by
      rw [hEq]
      refine (abs_add_le ..).trans ((add_le_add_left (abs_add_le ..) _).trans ?_)
      rw [abs_mul ((d t).1^2), abs_mul ((d t).1*(d t).2), abs_mul ((d t).2^2)]
      have h1 := mul_le_of_le_one_left (abs_nonneg (((z t).1^3*(z t).2)⁻¹ - 1)) hAbsU
      have h2 := mul_le_of_le_one_left (abs_nonneg (((z t).1^2*(z t).2^2)⁻¹ - 1)) hAbsUV
      have h3 := mul_le_of_le_one_left (abs_nonneg (((z t).1*(z t).2^3)⁻¹ - 1)) hAbsV
      exact add_le_add (add_le_add h1 h2) h3
  · linarith only [(abs_le.mp hBound).1]
  · linarith only [(abs_le.mp hBound).2]

private theorem abs_first_hessian_le_of_depth {z d : ℝ × ℝ}
    (hu : (1:ℝ)/3 ≤ z.1) (huv : z.1 ≤ z.2) (hd : euclideanSquare d = 1) :
    |lineHessian (fun x => 1/(2*x.1*x.2)) z d| ≤ 243 := by
  have hv := hu.trans huv
  have hU : 0 < z.1 := (by norm_num : (0:ℝ) < 1/3).trans_le hu
  have hV : 0 < z.2 := hU.trans_le huv
  rw [first_hessian_formula hU hV]
  change d.1^2+d.2^2=1 at hd
  have hX : |d.1^2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith only [hd, sq_nonneg d.2]
  have hY : |d.2^2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith only [hd, sq_nonneg d.1]
  have hXY : |d.1*d.2| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> nlinarith only [hd, sq_nonneg (d.1+d.2), sq_nonneg (d.1-d.2)]
  have hRatio {x t : ℝ} (hx : |x| ≤ 1) (ht : (1:ℝ)/81 ≤ t) : |x/t| ≤ 81 := by
    have hp := (by norm_num : (0:ℝ) < 1/81).trans_le ht
    rw [abs_div, abs_of_pos hp]
    apply (div_le_iff₀ hp).mpr
    linarith
  have hA : (1:ℝ)/81 ≤ z.1^3*z.2 := by
    calc
      (1:ℝ)/81 = ((1:ℝ)/3)^3 * (1/3) := by norm_num
      _ ≤ _ := by gcongr
  have hB : (1:ℝ)/81 ≤ z.1^2*z.2^2 := by
    calc
      (1:ℝ)/81 = ((1:ℝ)/3)^2 * (1/3)^2 := by norm_num
      _ ≤ _ := by gcongr
  have hC : (1:ℝ)/81 ≤ z.1*z.2^3 := by
    calc
      (1:ℝ)/81 = ((1:ℝ)/3) * (1/3)^3 := by norm_num
      _ ≤ _ := by gcongr
  calc
    _ ≤ (|d.1^2/(z.1^3*z.2)| + |d.1*d.2/(z.1^2*z.2^2)|) +
        |d.2^2/(z.1*z.2^3)| :=
      (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
    _ ≤ (81+81)+81 := add_le_add (add_le_add (hRatio hX hA) (hRatio hXY hB)) (hRatio hY hC)
    _ = _ := by norm_num

private theorem tendsto_readout_of_compact_level {X I : Type*} [TopologicalSpace X]
    {l : Filter I} {K : Set X} (hK : IsCompact K) {p : I → X} {f g : X → ℝ} {m a : ℝ}
    (hp : ∀ᶠ t in l, p t ∈ K) (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hF : Tendsto (fun t => f (p t)) l (𝓝 m))
    (hLevel : ∀ q ∈ K, f q = m → g q = a) :
    Tendsto (fun t => g (p t)) l (𝓝 a) := by
  have hMapK : K ∈ map p l := mem_map.mpr hp
  change map (g ∘ p) l ≤ 𝓝 a
  rw [← map_map, map_le_iff_le_comap, le_iff_ultrafilter]
  intro U hU
  obtain ⟨q, hq, hqU⟩ := hK.ultrafilter_le_nhds' U (hU hMapK)
  have hWithin : (U : Filter X) ≤ 𝓝[K] q :=
    le_inf hqU (hU.trans (le_principal_iff.mpr hMapK))
  have hUF : Tendsto f (U : Filter X) (𝓝 m) := by
    change map f (U : Filter X) ≤ 𝓝 m
    refine (map_mono hU).trans ?_
    rw [map_map]
    exact hF
  have hQ := tendsto_nhds_unique ((hf q hq).mono_left hWithin) hUF
  apply map_le_iff_le_comap.mp
  rw [← hLevel q hq hQ]
  exact (hg q hq).mono_left hWithin

private theorem anchor_level_localization {I : Type*} {l : Filter I} {δ : ℝ}
    (hδ : 0 < δ) {z d : I → ℝ × ℝ}
    (hDomain : ∀ᶠ t in l, δ ≤ (z t).1 ∧ (z t).1 ≤ (z t).2 ∧ (z t).2 ≤ 1 ∧
      euclideanSquare (d t) = 1)
    (hAnchor : Tendsto (fun t => lineHessian (limitingCost 1 0 0) (z t) (d t)) l (𝓝 4)) :
    Tendsto z l (𝓝 (1,1)) ∧ Tendsto (fun t => (d t).1 + (d t).2) l (𝓝 0) := by
  let K : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    {p | δ ≤ p.1.1 ∧ p.1.1 ≤ p.1.2 ∧ p.1.2 ≤ 1 ∧ euclideanSquare p.2 = 1}
  let f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p =>
    (p.1.2^5)⁻¹ * anchorRayleigh p.2 (p.1.2 / p.1.1)
  let p := fun t => (z t, d t)
  have hClosed : IsClosed K := by
    have h₁ : IsClosed {p : (ℝ × ℝ) × (ℝ × ℝ) | δ ≤ p.1.1} :=
      isClosed_le continuous_const continuous_fst.fst
    have h₂ : IsClosed {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 ≤ p.1.2} :=
      isClosed_le continuous_fst.fst continuous_fst.snd
    have h₃ : IsClosed {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.2 ≤ 1} :=
      isClosed_le continuous_fst.snd continuous_const
    have h₄ : IsClosed {p : (ℝ × ℝ) × (ℝ × ℝ) | euclideanSquare p.2 = 1} :=
      isClosed_eq (by unfold euclideanSquare; fun_prop) continuous_const
    exact h₁.inter (h₂.inter (h₃.inter h₄))
  have hCompact : IsCompact K := by
    have hBox : IsCompact ((Icc δ 1 ×ˢ Icc δ 1) ×ˢ
        (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1)) :=
      (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
    apply hBox.of_isClosed_subset hClosed
    rintro ⟨⟨u,v⟩,⟨x,y⟩⟩ h
    obtain ⟨hu, huv, hv, hd⟩ : δ ≤ u ∧ u ≤ v ∧ v ≤ 1 ∧ x^2+y^2=1 := h
    have hX : |x| ≤ 1 := by
      simpa only [abs_one] using sq_le_sq.mp (show x^2 ≤ (1:ℝ)^2 by nlinarith [sq_nonneg y])
    have hY : |y| ≤ 1 := by
      simpa only [abs_one] using sq_le_sq.mp (show y^2 ≤ (1:ℝ)^2 by nlinarith [sq_nonneg x])
    exact ⟨⟨⟨hu, huv.trans hv⟩, ⟨hu.trans huv, hv⟩⟩, abs_le.mp hX, abs_le.mp hY⟩
  have hf : ContinuousOn f K := by
    intro q hq
    have hu := hδ.trans_le hq.1
    have hv := hu.trans_le hq.2.1
    apply ContinuousAt.continuousWithinAt
    unfold f anchorRayleigh
    fun_prop (disch := positivity)
  have hp : ∀ᶠ t in l, p t ∈ K := hDomain
  have hLim : Tendsto (fun t => f (p t)) l (𝓝 4) :=
    hAnchor.congr' (hp.mono fun _ ht =>
      anchorHessian_formula (hδ.trans_le ht.1) ((hδ.trans_le ht.1).trans_le ht.2.1) _)
  have hLevel (q : (ℝ × ℝ) × (ℝ × ℝ)) (hq : q ∈ K) (he : f q = 4) :
      q.1 = (1,1) ∧ q.2.1 + q.2.2 = 0 := by
    have hu := hδ.trans_le hq.1
    have hv := hu.trans_le hq.2.1
    have eqH : lineHessian (limitingCost 1 0 0) q.1 q.2 = 4 := by
      rcases q with ⟨⟨u,v⟩, d⟩
      exact (anchorHessian_formula hu hv d).trans he
    have eqDepth : q.1 = (1,1) := by
      by_contra hne
      have hStrict := (pure_anchor_curvature_limit (by norm_num : (0:ℝ) < 1)).2.2.2
        q.1 q.2 hu hq.2.1 hq.2.2.1 hq.2.2.2 hne
      linarith
    refine ⟨eqDepth, ?_⟩
    have hd : q.2.1^2 + q.2.2^2 = 1 := hq.2.2.2
    rw [eqDepth, anchorHessian_formula (by norm_num) (by norm_num)] at eqH
    norm_num [anchorRayleigh] at eqH
    have hSq : (q.2.1+q.2.2)^2 = 0 := by nlinarith only [eqH, hd]
    exact sq_eq_zero_iff.mp hSq
  have hU : Tendsto (fun t => (z t).1) l (𝓝 1) :=
    tendsto_readout_of_compact_level hCompact hp hf continuous_fst.fst.continuousOn hLim
      (fun q hq he => congrArg Prod.fst (hLevel q hq he).1)
  have hV : Tendsto (fun t => (z t).2) l (𝓝 1) :=
    tendsto_readout_of_compact_level hCompact hp hf continuous_fst.snd.continuousOn hLim
      (fun q hq he => congrArg Prod.snd (hLevel q hq he).1)
  exact ⟨hU.prodMk_nhds hV,
    tendsto_readout_of_compact_level hCompact hp hf
      (continuous_snd.fst.add continuous_snd.snd).continuousOn hLim
      (fun q hq he => (hLevel q hq he).2)⟩

private theorem finite_cap_anchor_floor {α β γ c : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hGap : 0 < β + γ)
    (hc : c ∈ Ioc (0:ℝ) (1/2)) {z d : ℝ × ℝ} (hz : z ∈ depthTriangle 1)
    (hd : euclideanSquare d = 1) :
    3*α/(4*z.1^2*z.2) ≤ lineHessian (normalizeCost α β γ c) z d := by
  have hc' : c ∈ Ioc (0:ℝ) 1 := ⟨hc.1, hc.2.trans (by norm_num)⟩
  have hc'' : c ∈ Icc (0:ℝ) 1 := ⟨hc'.1.le,hc'.2⟩
  have hPos : 0 < β ∨ 0 < γ := by
    by_cases h : 0 < β
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hPhys := (transformedCost_strictConvex_of_positive (α := 0) le_rfl hβ hγ
    (Or.inr hPos)).convexOn
  have hPhys' : ConvexOn ℝ (depthTriangle c)
      (fun z => transformedCost 0 β γ z - 0 / 2 * euclideanSquare z) := by
    simpa using hPhys.subset (fun p hp => ⟨hp.1, hp.2.1, hp.2.2.trans hc'.2⟩)
      (depthTriangle_convex c)
  have hGapNonneg := hessian_lower_of_normalized_convex hc''
    ((normalize_modulus_iff (m := 0) hc').mp hPhys') (z,d) ⟨hz,hd⟩
  simp only [mul_zero] at hGapNonneg
  have hA := anchorCost_hessian_floor_extended hα ⟨hc.1.le,hc.2⟩
    ⟨hz.1, hz.2.1.le, hz.2.2⟩ d
  rw [hd,mul_one] at hA
  have hs : normalizeCost α β γ c = fun x =>
      normalizeCost α 0 0 c x + normalizeCost 0 β γ c x := by
    funext x
    simp only [normalizeCost,zero_mul,add_zero,zero_add,add_assoc]
  rw [hs, lineHessian_add
    (normalizeCost_slice_smoothAt (mem_rationalDomain hc'' hz))
    (normalizeCost_slice_smoothAt (mem_rationalDomain hc'' hz))]
  linarith

private theorem depth_one_third_of_floor {α : ℝ} (hα : 0 < α)
    {z : ℝ × ℝ} (hz : z ∈ depthTriangle 1)
    (hFloor : 3*α/(4*z.1^2*z.2) ≤ 5*α) : (1:ℝ)/3 ≤ z.1 := by
  have hDen : 0 < 4*z.1^2*z.2 := by
    have hp := hz.1.trans hz.2.1
    have hu := hz.1
    positivity
  have hBound := (div_le_iff₀ hDen).mp hFloor
  have hBound' : (3:ℝ) ≤ 5*(4*z.1^2*z.2) := by
    apply (mul_le_mul_iff_right₀ hα).mp
    convert hBound using 1 <;> ring
  by_contra! h
  have hu := hz.1
  have hDepth := mul_le_mul_of_nonneg_left hz.2.2 (sq_nonneg z.1)
  nlinarith only [hBound', hDepth, mul_pos (sub_pos.mpr h) (show 0 < 1/3+z.1 by positivity)]

private theorem cap_sublevel_localization {ι : Type*} {l : Filter ι}
    {F A G U linear smooth ε : ι → ℝ} {level : ℝ}
    (hU : Tendsto U l (𝓝 level))
    (hL : Tendsto linear l (𝓝 0)) (hR : Tendsto smooth l (𝓝 0))
    (hB : ∀ᶠ x in l, level ≤ A x ∧ 0 ≤ G x ∧ F x ≤ U x ∧ ε x ≤ 1/2 ∧
      |F x - A x - G x - linear x| ≤ smooth x + ε x * G x) :
    Tendsto A l (𝓝 level) ∧ Tendsto G l (𝓝 0) := by
  have hRhs := (hU.sub hL).add hR
  rw [sub_zero, add_zero] at hRhs
  have hPoint : ∀ᶠ x in l, A x + G x / 2 ≤ U x - linear x + smooth x := by
    filter_upwards [hB] with x ⟨_, hg, hF, hε, hErr⟩
    have h := (abs_le.mp hErr).1
    have hEps := mul_le_mul_of_nonneg_right hε hg
    linarith only [h, hEps, hF]
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRhs
    (hB.mono fun _ h => h.1) ?_, ?_⟩
  · filter_upwards [hB, hPoint] with x hx hy
    linarith only [hx.2.1, hy]
  · have hUpper := (hRhs.sub_const level).const_mul 2
    rw [sub_self, mul_zero] at hUpper
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (hB.mono fun _ h => h.2.1) ?_
    filter_upwards [hB, hPoint] with x hx hy
    linarith only [hx.1, hy]

private theorem physicalModulus_eq_hessian_inf {α β γ cap : ℝ}
    (hc : cap ∈ Ioc 0 1)
    (hBdd : BddBelow ((fun p => lineHessian (normalizeCost α β γ cap) p.1 p.2) ''
      cappedUnitDirections)) :
    cap ^ 5 * optimalPhysicalModulus α β γ cap =
      sInf ((fun p => lineHessian (normalizeCost α β γ cap) p.1 p.2) '' cappedUnitDirections) := by
  let H := fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
    lineHessian (normalizeCost α β γ cap) p.1 p.2
  let S := H '' cappedUnitDirections
  let m := sInf S
  have hc' : cap ∈ Icc (0:ℝ) 1 := ⟨hc.1.le,hc.2⟩
  have hPow : 0 < cap ^ 5 := pow_pos hc.1 _
  have hTrial : ((1/2,1), (1,0)) ∈ cappedUnitDirections := by
    change (0 < (1:ℝ)/2 ∧ 1/2 < 1 ∧ (1:ℝ) ≤ 1) ∧ (1:ℝ)^2 + 0^2 = 1
    norm_num
  have hNonempty : S.Nonempty := ⟨_, ⟨_, hTrial, rfl⟩⟩
  have hNorm : cap ^ 5 * (m / cap ^ 5) = m := by field_simp [hc.1.ne']
  have hGreatest : IsGreatest {k | ConvexOn ℝ (depthTriangle cap)
      (fun z => transformedCost α β γ z - k / 2 * euclideanSquare z)} (m / cap ^ 5) := by
    constructor
    · apply (normalize_modulus_iff hc).mpr
      rw [hNorm]
      exact normalized_convex_of_hessian_lower hc' (fun p hp => csInf_le hBdd ⟨p,hp,rfl⟩)
    · intro k hk
      have hLower := hessian_lower_of_normalized_convex hc' ((normalize_modulus_iff hc).mp hk)
      have hLe : cap ^ 5 * k ≤ m := by
        apply le_csInf hNonempty
        rintro x ⟨p,hp,rfl⟩
        exact hLower p hp
      exact (le_div_iff₀ hPow).mpr (by simpa only [mul_comm] using hLe)
  change _ = m
  rw [optimalPhysicalModulus, hGreatest.csSup_eq, hNorm]

private theorem physicalModulus_has_approximate_hessian_minimum {α β γ cap err : ℝ}
    (hc : cap ∈ Ioc 0 1) (herr : 0 < err)
    (hBdd : BddBelow ((fun p => lineHessian (normalizeCost α β γ cap) p.1 p.2) ''
      cappedUnitDirections)) :
    ∃ p ∈ cappedUnitDirections,
      lineHessian (normalizeCost α β γ cap) p.1 p.2 <
        cap ^ 5 * optimalPhysicalModulus α β γ cap + err := by
  rw [physicalModulus_eq_hessian_inf hc hBdd]
  have hTrial : ((1/2,1), (1,0)) ∈ cappedUnitDirections := by
    change (0 < (1:ℝ)/2 ∧ 1/2 < 1 ∧ (1:ℝ) ≤ 1) ∧ (1:ℝ)^2 + 0^2 = 1
    norm_num
  let H := fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
    lineHessian (normalizeCost α β γ cap) p.1 p.2
  have hNonempty : (H '' cappedUnitDirections).Nonempty := ⟨_, ⟨_, hTrial, rfl⟩⟩
  obtain ⟨_, ⟨p,hp,rfl⟩, h⟩ := exists_lt_of_csInf_lt hNonempty (lt_add_of_pos_right _ herr)
  exact ⟨p,hp,h⟩

private theorem approximate_minimum_perturbation {X P : Type*} {l : Filter X}
    {F G : X → P → ℝ} {p q : X → P} {s m : X → ℝ} {k : ℝ}
    (hMin : ∀ᶠ x in l, 0 < s x ∧
      F x (p x) ≤ m x + s x ^ 2 ∧ m x ≤ F x (q x) ∧ G x (q x) ≤ G x (p x))
    (hS : Tendsto s l (𝓝 0))
    (hP : Tendsto (fun x => (F x (p x) - G x (p x)) / s x) l (𝓝 k))
    (hQ : Tendsto (fun x => (F x (q x) - G x (q x)) / s x) l (𝓝 k)) :
    Tendsto (fun x => (m x - G x (q x)) / s x) l (𝓝 k) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun x => (F x (p x) - G x (p x)) / s x - s x) l (𝓝 k)
      from by simpa only [sub_zero] using hP.sub hS) hQ ?_ ?_
  · filter_upwards [hMin] with x hx
    have h : F x (p x) - G x (p x) ≤ m x - G x (q x) + s x ^ 2 := by linarith [hx.2.1,hx.2.2.2]
    have h' := div_le_div_of_nonneg_right h hx.1.le
    rw [add_div, pow_two, mul_div_cancel_left₀ _ hx.1.ne'] at h'
    linarith
  · filter_upwards [hMin] with x hx
    exact div_le_div_of_nonneg_right (sub_le_sub_right hx.2.2.1 _) hx.1.le

private theorem limitingCost_gap_split {α β γ : ℝ} {z : ℝ × ℝ}
    (hu : 0 < z.1) (huv : z.1 < z.2) :
    limitingCost α β γ z = limitingCost (α + β) 0 (β + γ) z := by
  rcases z with ⟨u, v⟩
  have hv := hu.trans huv
  have hg := (sub_pos.mpr huv).ne'
  unfold limitingCost
  dsimp only
  field_simp [hu.ne', hv.ne', hg]
  ring

private theorem limitingHessian_gap_split {α β γ : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ depthTriangle 1) (d : ℝ × ℝ) :
    lineHessian (limitingCost α β γ) z d =
      lineHessian (limitingCost (α + β) 0 (β + γ)) z d := by
  unfold lineHessian
  have hAt : Continuous (fun t : ℝ => t • d + z) := by fun_prop
  have hFirst : ∀ᶠ t : ℝ in 𝓝 0, 0 < (t • d + z).1 := by
    exact (continuousAt_const (y := (0 : ℝ))).eventually_lt hAt.fst.continuousAt (by simpa using hz.1)
  have hGap : ∀ᶠ t : ℝ in 𝓝 0, (t • d + z).1 < (t • d + z).2 := by
    exact hAt.fst.continuousAt.eventually_lt hAt.snd.continuousAt (by simpa using hz.2.1)
  have hEq : (fun t : ℝ => limitingCost α β γ (t • d + z)) =ᶠ[𝓝 0]
      (fun t : ℝ => limitingCost (α + β) 0 (β + γ) (t • d + z)) := by
    filter_upwards [hFirst, hGap] with t ht hg
    exact limitingCost_gap_split ht hg
  exact hEq.iteratedDeriv_eq 2

private theorem limitingHessian_mul_weights (a b c : ℝ) (z d : ℝ × ℝ) :
    lineHessian (limitingCost (a*b) 0 (a*c)) z d =
      a * lineHessian (limitingCost b 0 c) z d := by
  have hEq : limitingCost (a*b) 0 (a*c) = fun w => a * limitingCost b 0 c w := by
    funext w
    simp only [limitingCost, zero_div]
    ring
  rw [hEq]
  unfold lineHessian
  exact iteratedDeriv_const_mul_field a _

private theorem effective_weight_ratio {t : ℝ → ℝ}
    (ht : ∀ᶠ ε : ℝ in 𝓝[>] 0, t ε ∈ Icc 0 1) :
    Tendsto (fun ε => ε * t ε) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ε => ε / (1 + ε * t ε)) (𝓝[>] 0) (𝓝[>] 0) := by
  have hId : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hE : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hProd : Tendsto (fun ε => ε * t ε) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hId ?_ ?_
    · filter_upwards [ht, hE] with ε ht hε
      exact mul_nonneg hε.le ht.1
    · filter_upwards [ht, hE] with ε ht hε
      simpa using mul_le_mul_of_nonneg_left ht.2 hε.le
  refine ⟨hProd, ?_⟩
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have hOne : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds
    have hDen := hOne.add hProd
    have h := hId.div hDen (by norm_num : (1:ℝ) + 0 ≠ 0)
    change Tendsto (fun ε : ℝ => ε / (1 + ε * t ε)) (𝓝[>] 0) (𝓝 0)
    change Tendsto (fun ε : ℝ => ε / (1 + ε * t ε)) (𝓝[>] 0) (𝓝 (0 / (1 + 0))) at h
    simpa only [add_zero, zero_div] using h
  · filter_upwards [ht, hE] with ε ht hε
    exact div_pos hε (by linarith [mul_nonneg hε.le ht.1])

private noncomputable abbrev fourthRoot (x : ℝ) := Real.sqrt (Real.sqrt x)

private theorem fourthRoot_cont : Continuous fourthRoot :=
  Real.continuous_sqrt.comp Real.continuous_sqrt

private theorem fourthRoot_pow {x : ℝ} (hx : 0 ≤ x) : fourthRoot x ^ 4 = x := by
  change (Real.sqrt (Real.sqrt x)) ^ (2*2) = x
  rw [pow_mul, Real.sq_sqrt (Real.sqrt_nonneg x), Real.sq_sqrt hx]

private theorem fourthRoot_pos {x : ℝ} (hx : 0 < x) : 0 < fourthRoot x :=
  Real.sqrt_pos.2 (Real.sqrt_pos.2 hx)

private theorem effective_weight_scale {t : ℝ → ℝ}
    (ht : ∀ᶠ ε : ℝ in 𝓝[>] 0, t ε ∈ Icc 0 1) :
    Tendsto (fun ε => fourthRoot (ε / (1 + ε * t ε)) / fourthRoot ε)
      (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun ε => (ε * t ε) / fourthRoot ε) (𝓝[>] 0) (𝓝 0) := by
  have hId : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hOne : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds
  have hE : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hDen : Tendsto (fun ε => 1 + ε * t ε) (𝓝[>] 0) (𝓝 1) := by
    simpa only [add_zero] using hOne.add (effective_weight_ratio ht).1
  have hRootDen : Tendsto (fun ε => fourthRoot (1 + ε * t ε)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [Function.comp_def, fourthRoot, Real.sqrt_one] using
      fourthRoot_cont.continuousAt.tendsto.comp hDen
  constructor
  · have hInv := hRootDen.inv₀ (by norm_num)
    rw [inv_one] at hInv
    apply hInv.congr'
    filter_upwards [hE, ht] with ε hε ht
    have hpos := fourthRoot_pos hε
    change (fourthRoot (1 + ε * t ε))⁻¹ =
      fourthRoot (ε / (1 + ε * t ε)) / fourthRoot ε
    have hDiv : fourthRoot (ε / (1 + ε * t ε)) =
        fourthRoot ε / fourthRoot (1 + ε * t ε) := by
      unfold fourthRoot
      rw [Real.sqrt_div hε.le, Real.sqrt_div (Real.sqrt_nonneg ε)]
    rw [hDiv]
    have hden : 0 < 1 + ε * t ε := by linarith [mul_nonneg hε.le ht.1]
    field_simp [hpos.ne', (fourthRoot_pos hden).ne']
  · have hS : Tendsto fourthRoot (𝓝[>] 0) (𝓝 0) := by
      have h := fourthRoot_cont.continuousAt.tendsto.comp hId
      change Tendsto fourthRoot (𝓝[>] 0) (𝓝 (fourthRoot 0)) at h
      rw [show fourthRoot 0 = 0 by simp [fourthRoot]] at h
      exact h
    have hS3 : Tendsto (fun ε => fourthRoot ε ^ 3) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_pow (by decide : (3 : ℕ) ≠ 0)] using hS.pow 3
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hS3
    · filter_upwards [hE, ht] with ε hε ht
      exact div_nonneg (mul_nonneg hε.le ht.1) (fourthRoot_pos hε).le
    · filter_upwards [hE, ht] with ε hε ht
      apply (div_le_iff₀ (fourthRoot_pos hε)).mpr
      simpa only [← pow_succ, fourthRoot_pow hε.le, mul_one] using
        mul_le_mul_of_nonneg_left ht.2 hε.le

private abbrev Sample := (ℝ × ℝ) × (ℝ × ℝ)

private noncomputable def hess (α β γ : ℝ) (p : Sample) :=
  lineHessian (limitingCost α β γ) p.1 p.2

private noncomputable abbrev r₀ := fourthRoot (6/5 : ℝ)

private theorem hess_effective_weights {a ε t : ℝ} (hε : 0 < ε)
    (ht : t ∈ Icc 0 1) {p : Sample} (hp : p ∈ cappedUnitDirections) :
    hess a (a*ε*t) (a*ε*(1-t)) p =
      (a * (1+ε*t)) * hess 1 0 (ε/(1+ε*t)) p := by
  have hpos : 0 < 1 + ε*t := by linarith [mul_nonneg hε.le ht.1]
  have hAnchor : a + a*ε*t = (a * (1+ε*t)) * 1 := by ring
  have hGap : a*ε*t + a*ε*(1-t) = (a * (1+ε*t)) * (ε/(1+ε*t)) := by
    field_simp [hpos.ne']
    ring
  unfold hess
  rw [limitingHessian_gap_split hp.1, hAnchor, hGap, limitingHessian_mul_weights]

private theorem weak_gap_application {a : ℝ} (ha : 0 < a) (t : ℝ → ℝ)
    (ht : ∀ᶠ ε : ℝ in 𝓝[>] 0, t ε ∈ Icc 0 1) :
    let b := fun ε => a * ε * t ε
    let c := fun ε => a * ε * (1 - t ε)
    ∃ K : ℝ → ℝ,
      (∀ ε > 0, t ε ∈ Icc 0 1 →
        IsLeast (hess a (b ε) (c ε) '' capEdgeUnitDirections) (K ε) ∧
        (∀ p ∈ cappedUnitDirections, p.1.2 < 1 → K ε < hess a (b ε) (c ε) p)) ∧
      Tendsto (fun ε => (K ε / a - 4) / fourthRoot ε) (𝓝[>] 0) (𝓝 ((40/3)*r₀)) := by
  intro b c
  obtain ⟨L, hFixed, hValue, _⟩ := weak_outer_curvature_limit (α := 1) (by norm_num)
  simp only [one_mul, div_one] at hValue
  let η := fun ε => ε/(1+ε*t ε)
  let w := fun ε => a*(1+ε*t ε)
  let K := fun ε => w ε * L (η ε)
  have hPos (ε : ℝ) (hε : 0 < ε) (htε : t ε ∈ Icc 0 1) :
      0 < 1+ε*t ε := by linarith [mul_nonneg hε.le htε.1]
  have hη : Tendsto η (𝓝[>] 0) (𝓝[>] 0) := (effective_weight_ratio ht).2
  have hEventually : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  refine ⟨K, ?_, ?_⟩
  · intro ε hε htε
    have hw : 0 < w ε := mul_pos ha (hPos ε hε htε)
    obtain ⟨_, hMin, hBelow, _⟩ := hFixed (η ε) (div_pos hε (hPos ε hε htε))
    have hEq (p : Sample) (hp : p ∈ cappedUnitDirections) :
        hess a (b ε) (c ε) p = w ε * hess 1 0 (η ε) p :=
      hess_effective_weights hε htε hp
    have hLeast : IsLeast (hess a (b ε) (c ε) '' capEdgeUnitDirections) (K ε) := by
      obtain ⟨p, hp, hv⟩ := hMin.1
      refine ⟨⟨p, hp, (hEq p hp.1).trans (congrArg (fun z => w ε * z) hv)⟩, ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      rw [hEq q hq.1]
      exact mul_le_mul_of_nonneg_left (hMin.2 ⟨q, hq, rfl⟩) hw.le
    refine ⟨hLeast, ?_⟩
    intro p hp hv
    rw [hEq p hp]
    exact mul_lt_mul_of_pos_left (hBelow p hp hv) hw
  · have hUnit := (hValue.comp hη).mul (effective_weight_scale ht).1
    have hCorrection := (effective_weight_scale ht).2.mul
      (show Tendsto (fun ε : ℝ => L (η ε)) (𝓝[>] 0) (𝓝 4) from by
        have hS : Tendsto fourthRoot (𝓝[>] (0:ℝ)) (𝓝 0) := by
          have h := fourthRoot_cont.continuousAt.tendsto.comp
            (tendsto_id.mono_left nhdsWithin_le_nhds :
              Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0))
          simpa [fourthRoot] using h
        have hV : Tendsto L (𝓝[>] (0:ℝ)) (𝓝 4) := by
          have h := (hValue.mul hS).add_const 4
          rw [mul_zero, zero_add] at h
          apply h.congr'
          filter_upwards [hEventually] with ε hε
          change (L ε - 4) / fourthRoot ε * fourthRoot ε + 4 = L ε
          rw [div_mul_cancel₀ _ (fourthRoot_pos hε).ne', sub_add_cancel]
        exact hV.comp hη)
    have hSum := hUnit.add hCorrection
    rw [mul_one, zero_mul, add_zero] at hSum
    apply hSum.congr'
    filter_upwards [ht, hEventually] with ε htε hε
    have hηpos : 0 < η ε := div_pos hε (hPos ε hε htε)
    change ((L (η ε) - 4) / fourthRoot (η ε)) *
      (fourthRoot (η ε) / fourthRoot ε) + (ε*t ε) / fourthRoot ε * L (η ε) =
      (K ε / a - 4) / fourthRoot ε
    dsimp [K, w]
    field_simp [ha.ne', (fourthRoot_pos hε).ne', (fourthRoot_pos hηpos).ne']
    ring
private theorem zero_hessian_components {a b g : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ depthTriangle 1) (d : ℝ × ℝ) :
    lineHessian (limitingCost a b g) z d =
      (a+b) * lineHessian (limitingCost 1 0 0) z d +
      (b+g) * lineHessian (limitingCost 0 0 1) z d := by
  rw [limitingHessian_gap_split hz]
  let A := limitingCost 1 0 0
  let O := limitingCost 0 0 1
  have hF : limitingCost (a+b) 0 (b+g) = fun w => (a+b)*A w + (b+g)*O w := by
    funext w
    simp only [A, O, limitingCost, zero_div, zero_mul, zero_add, add_zero, one_mul]
    ring
  have hu := hz.1
  have hv := hu.trans hz.2.1
  have hgap := sub_pos.mpr hz.2.1
  have hA : ContDiffAt ℝ 2 A z := by
    have h : A = fun w => 1/(w.1^2*w.2) + 1/(w.1*w.2^2) := by
      funext w
      simp [A, limitingCost]
    rw [h]
    fun_prop (disch := positivity)
  have hO : ContDiffAt ℝ 2 O z := by
    have h : O = fun w => 1/(w.2^2*(w.2-w.1)) := by
      funext w
      simp [O, limitingCost]
    rw [h]
    fun_prop (disch := positivity)
  rw [hF, lineHessian_add (contDiffAt_const.mul hA) (contDiffAt_const.mul hO)]
  unfold lineHessian
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]

private theorem zero_outer_hessian_nonneg {z : ℝ × ℝ}
    (hz : z ∈ depthTriangle 1) (d : ℝ × ℝ) :
    0 ≤ lineHessian (limitingCost 0 0 1) z d := by
  have h := normalizedOuter_hessian_floor_extended (γ := 1) (c := 0) (by norm_num)
    (by norm_num) ⟨hz.1.le, hz.2.1, hz.2.2⟩ d
  rw [← normalizeCost_pureOuter, ← limitingHessian_eq hz] at h
  have hv := hz.1.trans hz.2.1
  have hg := sub_pos.mpr hz.2.1
  have hD : 0 ≤ euclideanSquare d := add_nonneg (sq_nonneg _) (sq_nonneg _)
  exact (by positivity : 0 ≤ 3 * (1:ℝ) * euclideanSquare d /
      (8 * z.2 ^ 2 * (z.2 - z.1))).trans h

private theorem cap_perturbation_on_localized_family {I : Type*} {l : Filter I}
    {a capRatio : ℝ} (ha : 0 < a)
    {b g c s U : I → ℝ} {p : I → Sample}
    (hβ : Tendsto b l (𝓝 0)) (hc : Tendsto c l (𝓝 0)) (hU : Tendsto U l (𝓝 (4*a)))
    (hRatio : Tendsto (fun t => c t / s t) l (𝓝 capRatio))
    (hDomain : ∀ᶠ t in l, 0 ≤ b t ∧ 0 ≤ g t ∧ c t ∈ Icc 0 (1/2) ∧
      0 < s t ∧ p t ∈ cappedUnitDirections ∧ (1:ℝ)/3 ≤ (p t).1.1)
    (hSub : ∀ᶠ t in l,
      lineHessian (normalizeCost a (b t) (g t) (c t)) (p t).1 (p t).2 ≤ U t) :
    Tendsto (fun t => (lineHessian (normalizeCost a (b t) (g t) (c t)) (p t).1 (p t).2 -
      hess a (b t) (g t) (p t)) / s t) l (𝓝 (capRatio*a/2)) := by
  let H := fun t => lineHessian (normalizeCost a (b t) (g t) (c t)) (p t).1 (p t).2
  let A := fun t => lineHessian (limitingCost 1 0 0) (p t).1 (p t).2
  let G := fun t => (b t+g t) * lineHessian (limitingCost 0 0 1) (p t).1 (p t).2
  let J := fun t => lineHessian (fun z => 1/(2*z.1*z.2)) (p t).1 (p t).2
  obtain ⟨C, hC, hComp⟩ := weighted_cap_first_order (b := 1/2) (δ := 1/3)
    (by norm_num) (by norm_num)
  have hA : ∀ᶠ t in l, 4 ≤ A t := by
    filter_upwards [hDomain] with t ht
    obtain ⟨hz, hd⟩ := ht.2.2.2.2.1
    have hLower := (pure_anchor_curvature_limit (α := 1) (by norm_num)).2.2.1
    simpa only [mul_one] using hLower (p t).1 (p t).2 hz.1 hz.2.1.le hz.2.2 hd
  have hG : ∀ᶠ t in l, 0 ≤ G t := by
    filter_upwards [hDomain] with t ht
    exact mul_nonneg (add_nonneg ht.1 ht.2.1) (zero_outer_hessian_nonneg ht.2.2.2.2.1.1 _)
  have hSmall : ∀ᶠ t in l, C*c t ≤ 1/2 := by
    have h := hc.const_mul C
    rw [mul_zero] at h
    exact h.eventually (Iic_mem_nhds (by norm_num))
  have hWeight : Tendsto (fun t => a+b t) l (𝓝 a) := by simpa only [add_zero] using hβ.const_add a
  have hWeight2 : Tendsto (fun t => a+2*b t) l (𝓝 a) := by
    simpa only [mul_zero, add_zero] using (hβ.const_mul 2).const_add a
  have hL : Tendsto (fun t => c t*(a+2*b t)*J t) l (𝓝 0) := by
    have h0 := hc.mul hWeight2
    rw [zero_mul] at h0
    have hM := h0.abs.const_mul 243
    rw [abs_zero, mul_zero] at hM
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [neg_zero] using hM.neg) hM ?_ ?_
    all_goals
      filter_upwards [hDomain] with t ht
      have hJ := abs_first_hessian_le_of_depth ht.2.2.2.2.2
        ht.2.2.2.2.1.1.2.1.le ht.2.2.2.2.1.2
      have hB := mul_le_mul_of_nonneg_left hJ (abs_nonneg (c t*(a+2*b t)))
      change |c t * (a + 2 * b t)| * |J t| ≤ _ at hB
      rw [← abs_mul] at hB
    · linarith only [(abs_le.mp hB).1]
    · linarith only [(abs_le.mp hB).2]
  have hSmooth : Tendsto (fun t => C*((a+b t)*c t^2+b t*c t^3)) l (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0), zero_pow (by decide : (3:ℕ) ≠ 0),
      mul_zero, zero_mul, zero_add] using
      ((hWeight.mul (hc.pow 2)).add (hβ.mul (hc.pow 3))).const_mul C
  have hErrorExact : ∀ᶠ t in l,
      |H t - hess a (b t) (g t) (p t) - c t*(a+2*b t)*J t| ≤
        C*((a+b t)*c t^2+b t*c t^3+c t*(p t).1.2*G t) := by
    filter_upwards [hDomain] with t ht
    obtain ⟨hb,hg,hcap,_,⟨hz,hd⟩,hdepth⟩ := ht
    have h := hComp (α := a) (β := b t) (γ := g t) hcap hz hdepth (p t).2
    rw [abs_of_nonneg (add_nonneg ha.le hb), abs_of_nonneg hb,
      abs_of_nonneg (add_nonneg hb hg), hd, mul_one] at h
    refine h.trans_eq ?_
    dsimp [G]
    ring
  have hComponents : ∀ᶠ t in l, hess a (b t) (g t) (p t) = (a+b t)*A t+G t := by
    filter_upwards [hDomain] with t ht
    exact zero_hessian_components ht.2.2.2.2.1.1 _
  have hLoc := cap_sublevel_localization (F := H) (A := fun t => (a+b t)*A t) (G := G)
    (ε := fun t => C*c t) hU hL hSmooth (by
      filter_upwards [hDomain, hA, hG, hSub, hSmall, hComponents, hErrorExact] with t hd hA hG hU hC' hSplit hE
      have hFloor : 4*a ≤ (a+b t)*A t := by
        have hMul := mul_le_mul_of_nonneg_left hA (add_nonneg ha.le hd.1)
        linarith only [hMul, hd.1]
      have hV := mul_le_mul_of_nonneg_right hd.2.2.2.2.1.1.2.2 (mul_nonneg hd.2.2.1.1 hG)
      have hErr := mul_le_mul_of_nonneg_left hV hC
      rw [hSplit, sub_add_eq_sub_sub] at hE
      refine ⟨hFloor, hG, hU, hC', hE.trans ?_⟩
      calc
        _ = C * ((a + b t) * c t ^ 2 + b t * c t ^ 3) + C * ((p t).1.2 * (c t * G t)) := by ring
        _ ≤ _ := by linarith only [hErr])
  have hA4 : Tendsto A l (𝓝 4) := by
    have hVal := hLoc.1.div hWeight ha.ne'
    rw [show (4*a)/a = 4 by field_simp [ha.ne']] at hVal
    refine hVal.congr' ?_
    filter_upwards [hDomain] with t ht
    change ((a+b t)*A t)/(a+b t) = A t
    field_simp [(add_pos_of_pos_of_nonneg ha ht.1).ne']
  obtain ⟨hDepth, hAnti⟩ := anchor_level_localization (δ := 1/3) (by norm_num) (z := fun t => (p t).1)
    (d := fun t => (p t).2) (hDomain.mono fun _ h => ⟨h.2.2.2.2.2,
      h.2.2.2.2.1.1.2.1.le, h.2.2.2.2.1.1.2.2, h.2.2.2.2.1.2⟩) hA4
  have hJ := first_hessian_tendsto_antiDiagonal hDepth hAnti
    (hDomain.mono fun _ h => h.2.2.2.2.1.2)
  have hV : Tendsto (fun t => (p t).1.2) l (𝓝 1) := continuous_snd.continuousAt.tendsto.comp hDepth
  have hRem : Tendsto (fun t => C*((a+b t)*c t+b t*c t^2+(p t).1.2*G t)*(c t/s t)) l (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, zero_mul, zero_add] using
      ((((hWeight.mul hc).add (hβ.mul (hc.pow 2))).add (hV.mul hLoc.2)).const_mul C).mul hRatio
  have hMain := (hRatio.mul hWeight2).mul hJ
  rw [show capRatio*a*(1/2) = capRatio*a/2 by ring] at hMain
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [sub_zero] using hMain.sub hRem)
    (by simpa only [add_zero] using hMain.add hRem) ?_ ?_
  all_goals
    filter_upwards [hDomain, hErrorExact] with t ht hE
    have hs := ht.2.2.2.1
    have hScaled : |(H t - hess a (b t) (g t) (p t))/s t - (c t/s t)*(a+2*b t)*J t| ≤
        C*((a+b t)*c t+b t*c t^2+(p t).1.2*G t)*(c t/s t) := by
      calc
        _ = |H t - hess a (b t) (g t) (p t) - c t*(a+2*b t)*J t| / s t := by
          rw [show (H t - hess a (b t) (g t) (p t))/s t - (c t/s t)*(a+2*b t)*J t =
            (H t - hess a (b t) (g t) (p t) - c t*(a+2*b t)*J t)/s t by ring,
            abs_div, abs_of_pos hs]
        _ ≤ _ := (div_le_div_of_nonneg_right hE hs.le).trans_eq (by ring)
  · linarith only [(abs_le.mp hScaled).1]
  · linarith only [(abs_le.mp hScaled).2]

private theorem finite_cap_trial_tendsto {I : Type*} {l : Filter I}
    {a : ℝ} (ha : 0 < a) {b g c : I → ℝ} {q : I → Sample}
    (hb : Tendsto b l (𝓝 0)) (hc : Tendsto c l (𝓝 0))
    (hZero : Tendsto (fun t => hess a (b t) (g t) (q t)) l (𝓝 (4*a)))
    (hDom : ∀ᶠ t in l, 0 ≤ b t ∧ 0 ≤ g t ∧ c t ∈ Icc 0 (1/2) ∧
      q t ∈ cappedUnitDirections ∧ (1:ℝ)/3 ≤ (q t).1.1) :
    Tendsto (fun t => lineHessian (normalizeCost a (b t) (g t) (c t)) (q t).1 (q t).2)
      l (𝓝 (4*a)) := by
  let J := fun t => lineHessian (fun z => 1/(2*z.1*z.2)) (q t).1 (q t).2
  let H := fun t => lineHessian (normalizeCost a (b t) (g t) (c t)) (q t).1 (q t).2
  let Q := fun t => (b t+g t) * lineHessian (limitingCost 0 0 1) (q t).1 (q t).2
  obtain ⟨C,hC,hBound⟩ := weighted_cap_first_order (b := 1/2) (δ := 1/3)
    (by norm_num) (by norm_num)
  have hGap : ∀ᶠ t in l, 0 ≤ Q t ∧ Q t ≤ hess a (b t) (g t) (q t) - 4*a := by
    filter_upwards [hDom] with t ⟨hb,hg,_,⟨hz,hd⟩,_⟩
    constructor
    · exact mul_nonneg (add_nonneg hb hg) (zero_outer_hessian_nonneg hz _)
    have hLower := (pure_anchor_curvature_limit (α := 1) (by norm_num)).2.2.1
      (q t).1 (q t).2 hz.1 hz.2.1.le hz.2.2 hd
    have hA := mul_le_mul_of_nonneg_left hLower (add_nonneg ha.le hb)
    change 4*1 ≤ _ at hLower
    rw [hess, zero_hessian_components hz]
    dsimp [Q]
    linarith only [hA,hb]
  have hQ : Tendsto Q l (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (by simpa only [sub_self] using hZero.sub_const (4*a))
    (hGap.mono fun _ h => h.1) (hGap.mono fun _ h => h.2)
  let E := fun t => C*((a+b t)*c t^2+b t*c t^3+c t*Q t) + c t*(a+2*b t)*243
  have hW : Tendsto (fun t => a+b t) l (𝓝 a) := by simpa only [add_zero] using hb.const_add a
  have hW2 : Tendsto (fun t => a+2*b t) l (𝓝 a) := by
    simpa only [mul_zero, add_zero] using (hb.const_mul 2).const_add a
  have hE : Tendsto E l (𝓝 0) := by
    simpa only [E, zero_pow (by decide : (2:ℕ) ≠ 0), zero_pow (by decide : (3:ℕ) ≠ 0),
      mul_zero, zero_mul, zero_add] using
      ((((hW.mul (hc.pow 2)).add (hb.mul (hc.pow 3))).add (hc.mul hQ)).const_mul C).add
        ((hc.mul hW2).mul_const 243)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [sub_zero] using hZero.sub hE)
    (by simpa only [add_zero] using hZero.add hE) ?_ ?_
  all_goals
    filter_upwards [hDom,hGap] with t ⟨hb,hg,hcap,⟨hz,hd⟩,hSep⟩ hGap
    have hB := hBound (α := a) (β := b t) (γ := g t) hcap hz hSep (q t).2
    rw [abs_of_nonneg (add_nonneg ha.le hb), abs_of_nonneg hb, abs_of_nonneg (add_nonneg hb hg),
      hd, mul_one] at hB
    have hLocal : |H t - hess a (b t) (g t) (q t) - c t*(a+2*b t)*J t| ≤
        C*((a+b t)*c t^2+b t*c t^3+c t*Q t) := by
      refine hB.trans ?_
      have hLe := mul_le_mul_of_nonneg_right hz.2.2 (mul_nonneg hcap.1 hGap.1)
      have hLe' := mul_le_mul_of_nonneg_left hLe hC
      have he : (b t + g t) * (c t * (q t).1.2) * lineHessian (limitingCost 0 0 1) (q t).1 (q t).2 =
          (q t).1.2 * (c t * Q t) := by dsimp [Q]; ring
      rw [he]
      linarith only [hLe']
    have hCoef : 0 ≤ c t*(a+2*b t) := mul_nonneg hcap.1 (add_nonneg ha.le (mul_nonneg (by norm_num) hb))
    have hLin := mul_le_mul_of_nonneg_left (abs_first_hessian_le_of_depth hSep hz.2.1.le hd) hCoef
    change c t*(a+2*b t)*|J t| ≤ _ at hLin
    have hJ1 := mul_le_mul_of_nonneg_left (le_abs_self (J t)) hCoef
    have hJ2 := mul_le_mul_of_nonneg_left (neg_abs_le (J t)) hCoef
  · change _ ≤ H t
    dsimp only [E]
    linarith only [(abs_le.mp hLocal).1,hJ2,hLin]
  · change H t ≤ _
    dsimp only [E]
    linarith only [(abs_le.mp hLocal).2,hJ1,hLin]

/-- Simultaneous cap and weak-gap asymptotics of the best curvature modulus. -/
theorem joint_curvature_limit :
    let readModulus := fun x : ℝ × ℝ × ℝ × ℝ =>
      x.2.2.2 ^ 5 * optimalPhysicalModulus x.1 x.2.1 x.2.2.1 x.2.2.2
    ∀ {a : ℝ}, 0 < a → ∀ t cap : ℝ → ℝ,
      (∀ᶠ ε : ℝ in 𝓝[>] 0, t ε ∈ Icc 0 1) → (∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < cap ε) →
      Tendsto cap (𝓝[>] 0) (𝓝 0) →
      let zeroBest := fun ε => sInf ((fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        lineHessian (limitingCost a (a*ε*t ε) (a*ε*(1-t ε))) p.1 p.2) '' cappedUnitDirections)
      Tendsto (fun ε => (zeroBest ε / a - 4) / fourthRoot ε) (𝓝[>] 0) (𝓝 ((40/3)*r₀)) ∧
      Tendsto (fun ε => (readModulus (a,a*ε*t ε,a*ε*(1-t ε),cap ε) - zeroBest ε) / (a * cap ε))
        (𝓝[>] 0) (𝓝 (1/2)) := by
  intro readModulus a ha t cap ht hc hCap zeroBest
  let l := 𝓝[>] (0:ℝ)
  let b := fun ε => a*ε*t ε
  let g := fun ε => a*ε*(1-t ε)
  let F := fun ε (p : Sample) => lineHessian (normalizeCost a (b ε) (g ε) (cap ε)) p.1 p.2
  let G := fun ε => hess a (b ε) (g ε)
  let m := fun ε => (cap ε)^5 * optimalPhysicalModulus a (b ε) (g ε) (cap ε)
  have hPos : ∀ᶠ ε : ℝ in l, 0 < ε := self_mem_nhdsWithin
  have hs : Tendsto fourthRoot l (𝓝 0) := by
    simpa [fourthRoot] using fourthRoot_cont.continuousAt.tendsto.comp
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (id : ℝ → ℝ) l (𝓝 0))
  have hβ : Tendsto b l (𝓝 0) := by
    have h := (effective_weight_ratio ht).1.const_mul a
    rw [mul_zero] at h
    refine h.congr (fun ε => ?_)
    dsimp [b]
    ring
  obtain ⟨L,hFixed,hValue⟩ := weak_gap_application ha t ht
  have hExists (ε : ℝ) (h : 0 < ε ∧ t ε ∈ Icc 0 1) :
      ∃ p ∈ capEdgeUnitDirections, G ε p = L ε := (hFixed ε h.1 h.2).1.1
  let q : ℝ → Sample := fun ε =>
    if h : 0 < ε ∧ t ε ∈ Icc 0 1 then Classical.choose (hExists ε h) else ((1/2,1),(1,0))
  have hQ (ε : ℝ) (h : 0 < ε ∧ t ε ∈ Icc 0 1) : q ε ∈ capEdgeUnitDirections ∧ G ε (q ε) = L ε := by
    simpa only [q,dite_eq_left h] using Classical.choose_spec (hExists ε h)
  have hQE : ∀ᶠ ε in l, q ε ∈ capEdgeUnitDirections ∧ G ε (q ε) = L ε := by
    filter_upwards [hPos,ht] with ε hε htε
    exact hQ ε ⟨hε,htε⟩
  have hL4 : Tendsto L l (𝓝 (4*a)) := by
    have hTmp := (((hValue.mul hs).add_const 4).mul_const a)
    rw [mul_zero,zero_add] at hTmp
    refine hTmp.congr' ?_
    filter_upwards [hPos] with ε hε
    rw [div_mul_cancel₀ _ (fourthRoot_pos hε).ne', sub_add_cancel, div_mul_cancel₀ _ ha.ne']
  have hDom : ∀ᶠ ε in l, 0 < ε ∧ t ε ∈ Icc 0 1 ∧ cap ε ∈ Ioc 0 (1/2) := by
    have hSmall := hCap.eventually (Iic_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
    filter_upwards [hPos,ht,hc,hSmall] with ε hε htε hcε hSmall
    exact ⟨hε,htε,hcε,hSmall⟩
  have hWeights {ε : ℝ} (hε : 0 < ε) (htε : t ε ∈ Icc 0 1) :
      0 ≤ b ε ∧ 0 ≤ g ε ∧ 0 < b ε+g ε := by
    refine ⟨mul_nonneg (mul_pos ha hε).le htε.1,
      mul_nonneg (mul_pos ha hε).le (sub_nonneg.mpr htε.2),?_⟩
    convert mul_pos ha hε using 1
    dsimp [b,g]
    ring
  have hZeroQ : Tendsto (fun ε => G ε (q ε)) l (𝓝 (4*a)) :=
    hL4.congr' (hQE.mono fun _ h => h.2.symm)
  have hQDom : ∀ᶠ ε in l, 0 ≤ b ε ∧ 0 ≤ g ε ∧ cap ε ∈ Icc 0 (1/2) ∧
      0 < cap ε ∧ q ε ∈ cappedUnitDirections ∧ (1:ℝ)/3 ≤ (q ε).1.1 := by
    have hCut := hZeroQ.eventually (Iic_mem_nhds (show 4*a < 5*a by linarith))
    filter_upwards [hDom,hQE,hCut] with ε hε hq hCut
    obtain ⟨hb,hg,_⟩ := hWeights hε.1 hε.2.1
    obtain ⟨hz,hd⟩ := hq.1.1
    have hAnchor := anchorCost_hessian_floor_extended (α := 1) (c := 0)
      (by norm_num) (by norm_num) ⟨hz.1,hz.2.1.le,hz.2.2⟩ (q ε).2
    rw [← limitingHessian_eq hz, hd, mul_one] at hAnchor
    have hPos : 0 < (q ε).1.2 := hz.1.trans hz.2.1
    have hA := mul_le_mul_of_nonneg_left hAnchor (add_nonneg ha.le hb)
    have hG := mul_nonneg (add_nonneg hb hg) (zero_outer_hessian_nonneg hz (q ε).2)
    change lineHessian (limitingCost a (b ε) (g ε)) (q ε).1 (q ε).2 ≤ _ at hCut
    rw [zero_hessian_components hz] at hCut
    have hFloor : 3*a/(4*(q ε).1.1^2*(q ε).1.2) ≤ 5*a := by
      have hMul := mul_le_mul_of_nonneg_right (show a ≤ a+b ε by linarith) (show 0 ≤ 3/(4*(q ε).1.1^2*(q ε).1.2) by positivity)
      simp only [mul_one] at hA
      have he : a*(3/(4*(q ε).1.1^2*(q ε).1.2)) = 3*a/(4*(q ε).1.1^2*(q ε).1.2) := by ring
      rw [he] at hMul
      linarith only [hMul,hA,hCut,hG]
    exact ⟨hb,hg,⟨hε.2.2.1.le,hε.2.2.2⟩,hε.2.2.1,hq.1.1,
      depth_one_third_of_floor ha hz hFloor⟩
  have hFQ : Tendsto (fun ε => F ε (q ε)) l (𝓝 (4*a)) :=
    finite_cap_trial_tendsto ha hβ hCap
      hZeroQ
      (hQDom.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2⟩)
  have hBdd {ε : ℝ} (h : 0 < ε ∧ t ε ∈ Icc 0 1 ∧ cap ε ∈ Ioc 0 (1/2)) :
      BddBelow (F ε '' cappedUnitDirections) := by
    obtain ⟨hb,hg,hGap⟩ := hWeights h.1 h.2.1
    refine ⟨0,?_⟩
    rintro _ ⟨r,⟨hz,hd⟩,rfl⟩
    have hFloor := finite_cap_anchor_floor ha hb hg hGap h.2.2 hz hd
    have hu := hz.1
    have hv := hu.trans hz.2.1
    exact (by positivity : 0 ≤ 3*a/(4*r.1.1^2*r.1.2)).trans hFloor
  have hCapLe {ε : ℝ} (h : 0 < ε ∧ t ε ∈ Icc 0 1 ∧ cap ε ∈ Ioc 0 (1/2)) :
      cap ε ∈ Ioc (0:ℝ) 1 := ⟨h.2.2.1,h.2.2.2.trans (by norm_num)⟩
  have hNear (ε : ℝ) (h : 0 < ε ∧ t ε ∈ Icc 0 1 ∧ cap ε ∈ Ioc 0 (1/2)) :
      ∃ p ∈ cappedUnitDirections, F ε p < m ε + (cap ε)^2 :=
    physicalModulus_has_approximate_hessian_minimum (hCapLe h) (sq_pos_of_pos h.2.2.1) (hBdd h)
  let p : ℝ → Sample := fun ε =>
    if h : 0 < ε ∧ t ε ∈ Icc 0 1 ∧ cap ε ∈ Ioc 0 (1/2) then Classical.choose (hNear ε h)
      else ((1/2,1),(1,0))
  have hP (ε : ℝ) (h : 0 < ε ∧ t ε ∈ Icc 0 1 ∧ cap ε ∈ Ioc 0 (1/2)) :
      p ε ∈ cappedUnitDirections ∧ F ε (p ε) < m ε+(cap ε)^2 := by
    simpa only [p,dite_eq_left h] using Classical.choose_spec (hNear ε h)
  have hLower {ε : ℝ} (h : 0 < ε ∧ t ε ∈ Icc 0 1 ∧ cap ε ∈ Ioc 0 (1/2))
      (r : Sample) (hr : r ∈ cappedUnitDirections) : m ε ≤ F ε r := by
    change (cap ε)^5 * optimalPhysicalModulus a (b ε) (g ε) (cap ε) ≤ F ε r
    rw [physicalModulus_eq_hessian_inf (hCapLe h) (hBdd h)]
    exact csInf_le (hBdd h) ⟨r,hr,rfl⟩
  let U := fun ε => F ε (q ε)+(cap ε)^2
  have hU : Tendsto U l (𝓝 (4*a)) := by simpa only [zero_pow (by decide : (2:ℕ) ≠ 0), add_zero] using hFQ.add (hCap.pow 2)
  have hUpperP : ∀ᶠ ε in l, F ε (p ε) ≤ U ε := by
    filter_upwards [hDom,hQE] with ε hε hq
    exact (hP ε hε).2.le.trans (add_le_add_left (hLower hε (q ε) hq.1.1) _)
  have hPDom : ∀ᶠ ε in l, 0 ≤ b ε ∧ 0 ≤ g ε ∧ cap ε ∈ Icc 0 (1/2) ∧
      0 < cap ε ∧ p ε ∈ cappedUnitDirections ∧ (1:ℝ)/3 ≤ (p ε).1.1 := by
    have hCut := hU.eventually (Iic_mem_nhds (show 4*a < 5*a by linarith))
    filter_upwards [hDom,hUpperP,hCut] with ε hε hPcut hCut
    obtain ⟨hb,hg,hGap⟩ := hWeights hε.1 hε.2.1
    obtain ⟨hp,_⟩ := hP ε hε
    have hFloor := depth_one_third_of_floor ha hp.1
      ((finite_cap_anchor_floor ha hb hg hGap hε.2.2 hp.1 hp.2).trans (hPcut.trans hCut))
    exact ⟨hb,hg,⟨hε.2.2.1.le,hε.2.2.2⟩,hε.2.2.1,hp,hFloor⟩
  have hRatio : Tendsto (fun ε => cap ε / cap ε) l (𝓝 1) :=
    tendsto_const_nhds.congr' (hc.mono fun _ h => (div_self h.ne').symm)
  have hPShift := cap_perturbation_on_localized_family ha hβ hCap hU hRatio hPDom hUpperP
  have hQShift := cap_perturbation_on_localized_family ha hβ hCap hFQ hRatio hQDom
    (Eventually.of_forall fun _ => le_rfl)
  have hLeast : ∀ᶠ ε in l, IsLeast (G ε '' cappedUnitDirections) (L ε) := by
    filter_upwards [hDom,hQE] with ε hε hq
    refine ⟨⟨q ε,hq.1.1,hq.2⟩,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨hEdge, hStrict⟩ := hFixed ε hε.1 hε.2.1
    rcases lt_or_eq_of_le hp.1.2.2 with he | he
    · exact (hStrict p hp he).le
    · exact hEdge.2 ⟨p,⟨hp,he⟩,rfl⟩
  have hMatch : ∀ᶠ ε in l, L ε = zeroBest ε :=
    hLeast.mono fun _ h => h.csInf_eq.symm
  have hMin : ∀ᶠ ε in l, 0 < cap ε ∧
      F ε (p ε) ≤ m ε+(cap ε)^2 ∧ m ε ≤ F ε (q ε) ∧ G ε (q ε) ≤ G ε (p ε) := by
    filter_upwards [hDom,hQE,hLeast] with ε hε hq hLeast
    obtain ⟨hp,hUpper⟩ := hP ε hε
    refine ⟨hε.2.2.1,hUpper.le,hLower hε (q ε) hq.1.1,?_⟩
    rw [hq.2]
    exact hLeast.2 ⟨p ε,hp,rfl⟩
  have hDiff := (approximate_minimum_perturbation hMin hCap hPShift hQShift).div_const a
  rw [show (1*a/2)/a = 1/2 by field_simp [ha.ne']] at hDiff
  refine ⟨hValue.congr' (hMatch.mono fun _ h => by rw [h]), hDiff.congr' ?_⟩
  filter_upwards [hMatch,hQE] with ε hMatch hq
  change (m ε - G ε (q ε))/cap ε/a = (m ε - zeroBest ε)/(a*cap ε)
  rw [hq.2, hMatch]
  ring

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedJointCurvatureLimit
