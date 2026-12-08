/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionQuadratic
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionQuadratic
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.LocalExtr.Basic]
   utility: none
   digest: The scale-one weighted optimum has an analytic root coordinate and a positive quadratic depth deficit. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingOptimizerPaths
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The quadratic weighted outer-depth transition

Compact sublevels separate admissible minimizers from node collisions. Stationarity
in the square-root outer coordinate determines the leading displacement. The baseline
inner curvature and the outer stationary slope give the analytic optimizer branch.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionQuadratic

open Filter Metric Set
open scoped Topology ContDiff
open AnchoredSamplingStability (triplePositiveFactor)
open AnchoredSamplingUniqueness (legalRatios)
open AnchoredSamplingWeightedOuter
open AnchoredSamplingWeightedTransition (weighted_outer_unique_transition)

private def outerToleranceEffect (z : ℝ × ℝ) : ℝ :=
  (8 - 2 * z.1) * triplePositiveFactor 1 z.2 / (z.2 - z.1)

private theorem weightedCost_perturbation {α β δ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hδ : δ ≤ α) {z : ℝ × ℝ} (hz : z ∈ legalRatios) :
    weightedCost α β (α - δ) 1 z.1 z.2 =
      weightedCost α β α 1 z.1 z.2 - δ * outerToleranceEffect z := by
  have hone : (1 : ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  rw [weightedCost_eq_scalar hα hβ (sub_nonneg.mpr hδ) hone hz.1 hz.2.1 hz.2.2,
    weightedCost_eq_scalar hα hβ hα hone hz.1 hz.2.1 hz.2.2]
  change ((8 - 2 * (1 * z.2)) * ((α + β) * triplePositiveFactor 1 z.1 - α * 1 / (4 * z.1)) +
    (8 - 2 * (1 * z.1)) * ((α - δ - α) * triplePositiveFactor 1 z.2 + α * 1 / (4 * z.2))) /
      (z.2 - z.1) =
    ((8 - 2 * (1 * z.2)) * ((α + β) * triplePositiveFactor 1 z.1 - α * 1 / (4 * z.1)) +
      (8 - 2 * (1 * z.1)) * ((α - α) * triplePositiveFactor 1 z.2 + α * 1 / (4 * z.2))) /
        (z.2 - z.1) - δ * outerToleranceEffect z
  unfold outerToleranceEffect
  ring

private theorem weighted_optimal_right_parameters {α : ℝ} (hα : 0 < α) :
    ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ ∈ Ioc 0 α := by
  have hle : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ ∈ Iio α :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hα)
  filter_upwards [self_mem_nhdsWithin, hle] with δ hδ hδ'
  exact ⟨hδ, hδ'.le⟩

private theorem weighted_optimizer_tendsto {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {opt : ℝ → ℝ × ℝ} (hopt : ∀ δ ∈ Icc (0 : ℝ) α,
      opt δ ∈ legalRatios ∧ IsMinOn
        (fun z : ℝ × ℝ => weightedCost α β (α - δ) 1 z.1 z.2) legalRatios (opt δ)) :
    Tendsto opt (𝓝[>] (0 : ℝ)) (𝓝 (opt 0)) := by
  let f (z : ℝ × ℝ) := weightedCost α β α 1 z.1 z.2
  let g := outerToleranceEffect
  let z₀ := opt 0
  have hone : (1 : ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have hmin₀ : z₀ ∈ legalRatios ∧ IsMinOn f legalRatios z₀ := by
    simpa only [z₀, f, sub_zero] using hopt 0 ⟨le_rfl, hα.le⟩
  have hg₀ : 0 ≤ g z₀ := by
    have hy := hmin₀.1.2.1.trans_le hmin₀.1.2.2
    have hgap := sub_pos.mpr hmin₀.1.2.1
    have hfactor : 0 ≤ 8 - 2 * z₀.1 := by linarith
    unfold g outerToleranceEffect triplePositiveFactor
    positivity
  have hx₀ := hmin₀.1.1
  have hgap₀ := sub_pos.mpr hmin₀.1.2.1
  have hf₀ : 0 < f z₀ := (by positivity : 0 < 3*β/(z₀.1^2*(z₀.2-z₀.1))).trans_le
    (weightedCost_lower hα.le hβ hα.le hone hmin₀.1.1 hmin₀.1.2.1 hmin₀.1.2.2)
  let r := 3*β / f z₀
  have hr : 0 < r := by dsimp [r]; positivity
  let K := Icc (0 : ℝ × ℝ) 1 ∩ {z | r ≤ z.1 ^ 2 * (z.2 - z.1)}
  have hK : IsCompact K := isCompact_Icc.inter_right
    (isClosed_le continuous_const ((continuous_fst.pow 2).mul (continuous_snd.sub continuous_fst)))
  have hlegalK : K ⊆ legalRatios := by
    intro z hz
    have hx : 0 ≤ z.1 := hz.1.1.1
    have hprod : 0 < z.1^2*(z.2-z.1) := hr.trans_le hz.2
    have hx' : 0 < z.1 := lt_of_le_of_ne hx (fun he => by simp [← he] at hprod)
    have hgap : 0 < z.2-z.1 := pos_of_mul_pos_right hprod (sq_nonneg _)
    exact ⟨hx', sub_pos.mp hgap, hz.1.2.2⟩
  have hcompactOpt (δ : ℝ) (hδ : δ ∈ Icc (0 : ℝ) α) : opt δ ∈ K := by
    have h := hopt δ hδ
    have hupper : weightedCost α β (α - δ) 1 (opt δ).1 (opt δ).2 ≤ f z₀ := by
      apply (h.2 hmin₀.1).trans
      change weightedCost α β (α - δ) 1 z₀.1 z₀.2 ≤ f z₀
      rw [weightedCost_perturbation hα.le hβ.le hδ.2 hmin₀.1]
      exact sub_le_self _ (mul_nonneg hδ.1 hg₀)
    have hlower := weightedCost_lower hα.le hβ (sub_nonneg.mpr hδ.2)
      hone h.1.1 h.1.2.1 h.1.2.2
    have hx := h.1.1
    have hgap := sub_pos.mpr h.1.2.1
    have hprod : 0 < (opt δ).1^2*((opt δ).2-(opt δ).1) := by positivity
    refine ⟨⟨⟨h.1.1.le, (h.1.1.trans h.1.2.1).le⟩,
      ⟨h.1.2.1.le.trans h.1.2.2, h.1.2.2⟩⟩, ?_⟩
    apply (div_le_iff₀ hf₀).2
    calc
      3 * β ≤ f z₀ * ((opt δ).1 ^ 2 * ((opt δ).2 - (opt δ).1)) :=
        (div_le_iff₀ hprod).1 (hlower.trans hupper)
      _ = _ := mul_comm ..
  have hf : ContinuousOn f legalRatios := weightedCost_continuousOn hα.le hβ.le hα.le hone
  have hg : ContinuousOn g legalRatios := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    have hy : z.2 ≠ 0 := (hz.1.trans hz.2.1).ne'
    have hgap : z.2 - z.1 ≠ 0 := (sub_pos.mpr hz.2.1).ne'
    unfold g outerToleranceEffect triplePositiveFactor
    fun_prop (disch := positivity)
  obtain ⟨_, _, hunique, _⟩ := weighted_outer_unique_transition hα.le hβ hα.le
  have hunique₁ := hunique 1 hone
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  let B := K ∩ (ball z₀ ε)ᶜ
  have hB : IsCompact B := hK.inter_right isOpen_ball.isClosed_compl
  have hBlegal : B ⊆ legalRatios := fun _ hz => hlegalK hz.1
  have hstrict : ∀ w ∈ B, f z₀ < f w := by
    intro w hw
    apply lt_of_le_of_ne (hmin₀.2 (hBlegal hw))
    intro he
    have hmw : IsMinOn f legalRatios w := fun p hp => he ▸ hmin₀.2 hp
    have heq : w = z₀ := hunique₁.unique ⟨hBlegal hw, hmw⟩ hmin₀
    apply hw.2
    rw [heq]
    exact mem_ball_self hε
  obtain ⟨m, hm, hmass⟩ := hB.exists_forall_le' (hf.mono hBlegal) (a := f z₀) hstrict
  obtain ⟨M, hM⟩ := hB.bddAbove_image
    ((((hg.mono hBlegal).sub continuousOn_const).abs) :
      ContinuousOn (fun w => |g w - g z₀|) B)
  let N := max M 0 + 1
  have hN : 0 < N := by dsimp [N]; positivity
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ ∈ Iio ((m - f z₀) / N) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (div_pos (sub_pos.mpr hm) hN))
  filter_upwards [weighted_optimal_right_parameters hα, hsmall] with δ hδ hδsmall
  have hδα : δ ∈ Icc (0 : ℝ) α := ⟨hδ.1.le, hδ.2⟩
  have hoptδ := hopt δ hδα
  by_contra! hfar
  have hBδ : opt δ ∈ B := ⟨hcompactOpt δ hδα, fun hb => (not_lt_of_ge hfar) (mem_ball.mp hb)⟩
  have hbound : g (opt δ) - g z₀ ≤ N := (le_abs_self _).trans
    ((hM (mem_image_of_mem _ hBδ)).trans (by dsimp [N]; linarith [le_max_left M 0]))
  have hcompare := hoptδ.2 hmin₀.1
  change weightedCost α β (α - δ) 1 (opt δ).1 (opt δ).2 ≤
    weightedCost α β (α - δ) 1 z₀.1 z₀.2 at hcompare
  rw [weightedCost_perturbation hα.le hβ.le hδ.2 hoptδ.1,
    weightedCost_perturbation hα.le hβ.le hδ.2 hmin₀.1] at hcompare
  have hpert := mul_le_mul_of_nonneg_left hbound hδ.1.le
  have hdelta := (lt_div_iff₀ hN).1 (mem_Iio.mp hδsmall)
  change f (opt δ) - δ * g (opt δ) ≤ f z₀ - δ * g z₀ at hcompare
  linarith [hmass (opt δ) hBδ]

private theorem outer_root_stationarity {α δ A x q : ℝ}
    (hy : 1 - q ^ 2 ≠ 0) (hg : 1 - x - q ^ 2 ≠ 0)
    (hmin : IsLocalMin
      (fun s : ℝ => (A + α / (4 * (1 - s ^ 2)) -
        δ * ((1 + s) / (2 * (1 - s ^ 2) ^ 2))) / (1 - x - s ^ 2)) q) :
    q * (α * (1 - x - q ^ 2) / (2 * (1 - q ^ 2) ^ 2) +
      2 * (A + α / (4 * (1 - q ^ 2)))) =
    δ * ((1 + q) * (1 + 3 * q) * (1 - x - q ^ 2) / (2 * (1 - q ^ 2) ^ 3) +
      2 * q * ((1 + q) / (2 * (1 - q ^ 2) ^ 2))) := by
  have hs : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2 * q) q := by
    convert ((hasDerivAt_id q).pow 2).const_sub 1 using 1 <;> simp
  have hgap : HasDerivAt (fun s : ℝ => 1 - x - s ^ 2) (-2 * q) q := by
    convert ((hasDerivAt_id q).pow 2).const_sub (1 - x) using 1 <;> simp
  have hbase : HasDerivAt (fun s : ℝ => α / (4 * (1 - s ^ 2)))
      (q * α / (2 * (1 - q ^ 2) ^ 2)) q := by
    convert (hasDerivAt_const q α).fun_div (hs.const_mul 4)
      (mul_ne_zero (by norm_num) hy) using 1
    field_simp [hy]
    ring
  have houter : HasDerivAt (fun s : ℝ => (1 + s) / (2 * (1 - s ^ 2) ^ 2))
      ((1 + q) * (1 + 3 * q) / (2 * (1 - q ^ 2) ^ 3)) q := by
    have hd : HasDerivAt (fun s : ℝ => 2 * (1 - s ^ 2) ^ 2)
        (-8 * q * (1 - q ^ 2)) q := by
      convert (hs.fun_pow 2).const_mul 2 using 1
      norm_num
      ring
    convert ((hasDerivAt_id q).const_add 1).fun_div hd
      (mul_ne_zero (by norm_num) (pow_ne_zero _ hy)) using 1
    all_goals simp only [id_eq]
    field_simp [hy]
    ring
  have hfull := ((hbase.const_add A).sub (houter.const_mul δ)).div hgap hg
  change HasDerivAt (fun s : ℝ => (A + α / (4 * (1 - s ^ 2)) -
    δ * ((1 + s) / (2 * (1 - s ^ 2) ^ 2))) / (1 - x - s ^ 2)) _ q at hfull
  have hz := hmin.deriv_eq_zero
  rw [hfull.deriv] at hz
  have hnum := (div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero _ hg)
  simp only [Pi.sub_apply] at hnum
  linear_combination hnum

private def scaleOneInnerCost (α β x : ℝ) : ℝ :=
  (α + β) * triplePositiveFactor 1 x - α / (4 * x)

private theorem weightedCost_root_slice {α β δ x q : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : δ ≤ α)
    (hx : 0 < x) (hq : 0 ≤ q) (hgap : x < 1 - q ^ 2) :
    weightedCost α β (α - δ) 1 x (1 - q ^ 2) =
      (8 - 2 * x) * ((scaleOneInnerCost α β x + α / (4 * (1 - q ^ 2)) -
        δ * ((1 + q) / (2 * (1 - q ^ 2) ^ 2))) / (1 - x - q ^ 2)) -
        2 * scaleOneInnerCost α β x := by
  rw [weightedCost_eq_scalar hα hβ (sub_nonneg.mpr hδ) ⟨zero_lt_one, le_rfl⟩
    hx hgap (sub_le_self _ (sq_nonneg q))]
  change ((8 - 2 * (1 * (1 - q ^ 2))) *
      ((α + β) * triplePositiveFactor 1 x - α * 1 / (4 * x)) +
      (8 - 2 * (1 * x)) * ((α - δ - α) * triplePositiveFactor 1 (1 - q ^ 2) +
        α * 1 / (4 * (1 - q ^ 2)))) / (1 - q ^ 2 - x) = _
  have hP : triplePositiveFactor 1 (1 - q ^ 2) = (1 + q) / (2 * (1 - q ^ 2) ^ 2) := by
    unfold triplePositiveFactor
    rw [one_mul, sub_sub_cancel, Real.sqrt_sq_eq_abs, abs_of_nonneg hq]
  rw [hP]
  simp only [one_mul, mul_one, sub_sub_cancel_left]
  change ((8 - 2 * (1 - q ^ 2)) * scaleOneInnerCost α β x +
      (8 - 2 * x) * (-δ * ((1 + q) / (2 * (1 - q ^ 2) ^ 2)) +
        α / (4 * (1 - q ^ 2)))) / (1 - q ^ 2 - x) = _
  generalize scaleOneInnerCost α β x = A
  generalize ((1 + q) / (2 * (1 - q ^ 2) ^ 2)) = P
  generalize α / (4 * (1 - q ^ 2)) = C
  rw [show 1 - q ^ 2 - x = 1 - x - q ^ 2 by ring]
  have hg : 1 - x - q ^ 2 ≠ 0 := by linarith
  field_simp [hg]
  ring

private def outerDenom (α β x q : ℝ) : ℝ :=
  α * (1 - x - q ^ 2) / (2 * (1 - q ^ 2) ^ 2) +
    2 * (scaleOneInnerCost α β x + α / (4 * (1 - q ^ 2)))

private def outerNumer (x q : ℝ) : ℝ :=
  (1 + q) * (1 + 3 * q) * (1 - x - q ^ 2) / (2 * (1 - q ^ 2) ^ 3) +
    2 * q * ((1 + q) / (2 * (1 - q ^ 2) ^ 2))

private theorem weighted_outer_root_stationary {α β δ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 < β) (hδ : δ ∈ Ioc 0 α) {z : ℝ × ℝ}
    (hz : z ∈ legalRatios)
    (hm : IsMinOn (fun u : ℝ × ℝ => weightedCost α β (α - δ) 1 u.1 u.2) legalRatios z) :
    let x := z.1
    let q := Real.sqrt (1 - z.2)
    q * outerDenom α β x q = δ * outerNumer x q := by
  dsimp only [outerDenom, outerNumer]
  let x := z.1
  let q := Real.sqrt (1 - z.2)
  let A := scaleOneInnerCost α β x
  have hy₁ : z.2 < 1 := (weighted_outer_endpoint_criterion hα hβ
    (sub_nonneg.mpr hδ.2)).2.2 (sub_lt_self _ hδ.1) z ⟨hz, hm⟩
  have hq : 0 < q := Real.sqrt_pos.2 (sub_pos.mpr hy₁)
  have hq_sq : 1 - q ^ 2 = z.2 := by
    nlinarith only [Real.sq_sqrt (sub_nonneg.mpr hz.2.2)]
  have hx : 0 < x := hz.1
  have hgap : x < 1 - q ^ 2 := hq_sq.symm ▸ hz.2.1
  have hevent : ∀ᶠ s : ℝ in 𝓝 q, 0 < s ∧ x < 1 - s ^ 2 := by
    have hc : ContinuousAt (fun s : ℝ => 1 - s ^ 2) q := by fun_prop
    filter_upwards [Ioi_mem_nhds hq, hc.preimage_mem_nhds (Ioi_mem_nhds hgap)] with s hs hu
    exact ⟨hs, hu⟩
  have hl : IsLocalMin
      (fun s : ℝ => (A + α / (4 * (1 - s ^ 2)) -
        δ * ((1 + s) / (2 * (1 - s ^ 2) ^ 2))) / (1 - x - s ^ 2)) q := by
    filter_upwards [hevent] with s hs
    have hle := hm (show (x, 1 - s ^ 2) ∈ legalRatios from
      ⟨hx, hs.2, sub_le_self _ (sq_nonneg s)⟩)
    change weightedCost α β (α - δ) 1 x z.2 ≤ weightedCost α β (α - δ) 1 x (1 - s ^ 2)
      at hle
    rw [← hq_sq, weightedCost_root_slice hα hβ.le hδ.2 hx hq.le hgap,
      weightedCost_root_slice hα hβ.le hδ.2 hx hs.1.le hs.2] at hle
    have hpos : 0 < 8 - 2 * x := by
      dsimp only [x]
      linarith [hz.2.1, hz.2.2]
    apply le_of_mul_le_mul_left _ hpos
    linarith only [hle]
  exact outer_root_stationarity (by rw [hq_sq]; exact (hz.1.trans hz.2.1).ne')
    (by linarith) hl

private theorem scaleOneInnerCost_pos {α β x : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hx : 0 < x) (hx₁ : x < 1) : 0 < scaleOneInnerCost α β x := by
  have hnum : 0 < 2 * (1 + Real.sqrt (1 - x)) - x := by
    linarith [Real.sqrt_nonneg (1 - x)]
  have hP : 0 < triplePositiveFactor 1 x := by
    unfold triplePositiveFactor
    positivity
  have hsplit : scaleOneInnerCost α β x =
      α * ((2 * (1 + Real.sqrt (1 - x)) - x) / (4 * x ^ 2)) +
      β * triplePositiveFactor 1 x := by
    unfold scaleOneInnerCost triplePositiveFactor
    simp only [one_mul]
    field_simp [hx.ne']
    ring
  rw [hsplit]
  positivity

/-- The scale-one outer depth leaves the endpoint at quadratic order as its
tolerance decreases from the anchor tolerance. -/
theorem weighted_outer_quadratic_gap {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (opt : ℝ → ℝ × ℝ) (hopt : ∀ δ ∈ Icc (0 : ℝ) α,
      opt δ ∈ legalRatios ∧ IsMinOn
        (fun z : ℝ × ℝ => weightedCost α β (α - δ) 1 z.1 z.2) legalRatios (opt δ)) :
    let x₀ := (opt 0).1
    let A₀ := (α + β) * triplePositiveFactor 1 x₀ - α / (4 * x₀)
    let C := (1 - x₀) / (4 * A₀ + α * (2 - x₀))
    0 < C ∧
      Tendsto (fun δ => Real.sqrt (1 - (opt δ).2) / δ) (𝓝[>] (0 : ℝ)) (𝓝 C) ∧
      Tendsto (fun δ => (1 - (opt δ).2) / δ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (C ^ 2)) := by
  dsimp only
  let x₀ := (opt 0).1
  let A₀ := scaleOneInnerCost α β x₀
  let C := (1 - x₀) / (4 * A₀ + α * (2 - x₀))
  change 0 < C ∧ _ ∧ _
  let x := fun δ : ℝ => (opt δ).1
  let q := fun δ : ℝ => Real.sqrt (1 - (opt δ).2)
  let D := fun p : ℝ × ℝ => outerDenom α β p.1 p.2
  let N := fun p : ℝ × ℝ => outerNumer p.1 p.2
  have h_one : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have hzero : (0 : ℝ) ∈ Icc 0 α := ⟨le_rfl, hα.le⟩
  have hopt₀ := hopt 0 hzero
  rw [sub_zero] at hopt₀
  have hy₀ := (weighted_outer_endpoint_criterion hα.le hβ hα.le).2.1.mpr le_rfl
    1 h_one (opt 0) hopt₀
  have hx₀ : 0 < x₀ := hopt₀.1.1
  have hx₁ : x₀ < 1 := hopt₀.1.2.1.trans_le hopt₀.1.2.2
  have hApos : 0 < A₀ := scaleOneInnerCost_pos hα.le hβ hx₀ hx₁
  have hden : 0 < 4 * A₀ + α * (2 - x₀) :=
    add_pos (by positivity) (mul_pos hα (by linarith))
  have hC : 0 < C := div_pos (sub_pos.mpr hx₁) hden
  have hoptT := weighted_optimizer_tendsto hα hβ hopt
  have hxT : Tendsto x (𝓝[>] (0 : ℝ)) (𝓝 x₀) :=
    continuous_fst.continuousAt.tendsto.comp hoptT
  have hsndT : Tendsto (fun δ : ℝ => (opt δ).2) (𝓝[>] (0 : ℝ)) (𝓝 (opt 0).2) :=
    continuous_snd.continuousAt.tendsto.comp hoptT
  have hdepthT : Tendsto (fun δ : ℝ => 1 - (opt δ).2) (𝓝[>] (0 : ℝ))
      (𝓝 (1 - (opt 0).2)) := tendsto_const_nhds.sub hsndT
  have hqT : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [q, hy₀, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hdepthT
  have hpair := hxT.prodMk_nhds hqT
  have hDc : ContinuousAt D (x₀, 0) := by
    unfold D outerDenom scaleOneInnerCost triplePositiveFactor
    fun_prop (disch := simp [hx₀.ne'])
  have hNc : ContinuousAt N (x₀, 0) := by
    unfold N outerNumer
    fun_prop (disch := norm_num)
  have hD : Tendsto (fun δ => D (x δ, q δ)) (𝓝[>] (0 : ℝ)) (𝓝 (D (x₀, 0))) :=
    hDc.tendsto.comp hpair
  have hN : Tendsto (fun δ => N (x δ, q δ)) (𝓝[>] (0 : ℝ)) (𝓝 (N (x₀, 0))) :=
    hNc.tendsto.comp hpair
  have hD₀ : D (x₀, 0) = (4 * A₀ + α * (2 - x₀)) / 2 := by
    dsimp only [D, outerDenom, A₀]
    norm_num
    ring
  have hN₀ : N (x₀, 0) = (1 - x₀) / 2 := by norm_num [N, outerNumer]
  have hDpos : 0 < D (x₀, 0) := by
    rw [hD₀]
    exact half_pos hden
  have hDE : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < D (x δ, q δ) :=
    hD.eventually (Ioi_mem_nhds hDpos)
  have hδ := weighted_optimal_right_parameters hα
  have hND : N (x₀, 0) / D (x₀, 0) = C := by
    rw [hD₀, hN₀, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have hratio : Tendsto (fun δ => q δ / δ) (𝓝[>] (0 : ℝ)) (𝓝 C) := by
    have h := hN.div hD hDpos.ne'
    rw [hND] at h
    apply h.congr'
    filter_upwards [hδ, hDE] with δ hδ hDE
    have hmin := hopt δ ⟨hδ.1.le, hδ.2⟩
    have he := weighted_outer_root_stationary hα.le hβ hδ hmin.1 hmin.2
    change q δ * D (x δ, q δ) = δ * N (x δ, q δ) at he
    apply (div_eq_div_iff hDE.ne' hδ.1.ne').2
    rw [mul_comm (N (x δ, q δ))]
    exact he.symm
  refine ⟨hC, hratio, ?_⟩
  apply (hratio.pow 2).congr'
  filter_upwards [hδ] with δ hδ
  have hbound := (hopt δ ⟨hδ.1.le, hδ.2⟩).1.2.2
  simp only [q, div_pow, Real.sq_sqrt (sub_nonneg.mpr hbound)]

private def reciprocalTerm (a p x : ℝ) : ℝ :=
  x ^ (-a) * (1 - x) ^ (-p)

private def reciprocalLogSlope (a p x : ℝ) : ℝ :=
  -a / x + p / (1 - x)

private theorem reciprocalTerm_hasDeriv {a p x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (reciprocalTerm a p) (reciprocalTerm a p x * reciprocalLogSlope a p x) x := by
  have hx0 := hx.1.ne'
  have hs := (sub_pos.mpr hx.2).ne'
  have ha := (hasDerivAt_id x).rpow_const (p := -a) (Or.inl hx0)
  have hb := ((hasDerivAt_id x).const_sub 1).rpow_const (p := -p) (Or.inl hs)
  unfold reciprocalTerm reciprocalLogSlope
  convert ha.fun_mul hb using 1
  all_goals simp only [id_eq]
  rw [Real.rpow_sub_one hx0, Real.rpow_sub_one hs]
  field_simp [hx0, hs]

private theorem reciprocalLogSlope_hasDeriv {a p x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (reciprocalLogSlope a p) (a / x ^ 2 + p / (1 - x) ^ 2) x := by
  have hx0 := hx.1.ne'
  have hs := (sub_pos.mpr hx.2).ne'
  have ha := (hasDerivAt_const x (-a)).fun_div (hasDerivAt_id x) hx0
  have hb := (hasDerivAt_const x p).fun_div ((hasDerivAt_id x).const_sub 1) hs
  unfold reciprocalLogSlope
  convert ha.fun_add hb using 1
  all_goals simp only [id_eq]
  ring

private theorem reciprocalTerm_deriv2_pos {a p x : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) (hap : 0 < a + p) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < deriv (deriv (reciprocalTerm a p)) x := by
  have he : deriv (reciprocalTerm a p) =ᶠ[𝓝 x]
      fun y => reciprocalTerm a p y * reciprocalLogSlope a p y := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (reciprocalTerm_hasDeriv (a := a) (p := p) hy).deriv
  rw [(((reciprocalTerm_hasDeriv (a := a) (p := p) hx).mul
    (reciprocalLogSlope_hasDeriv (a := a) (p := p) hx)).congr_of_eventuallyEq he).deriv]
  have hpw : 0 < reciprocalTerm a p x := by
    unfold reciprocalTerm
    exact mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)
  have hpos : 0 < a / x ^ 2 + p / (1 - x) ^ 2 := by
    have hx0 := hx.1
    have hy0 := sub_pos.mpr hx.2
    by_cases ha' : 0 < a
    · exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
    · have hp' : 0 < p := by linarith [le_of_not_gt ha']
      exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  have hsum : 0 < reciprocalLogSlope a p x ^ 2 + (a / x ^ 2 + p / (1 - x) ^ 2) :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) hpos
  convert mul_pos hpw hsum using 1
  ring

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter (weightedCost weightedCost_eq_scalar)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability (triplePositiveFactor)

private def baselineExpansion (α β x : ℝ) : ℝ :=
  α / 2 + (3 * α / 2) * reciprocalTerm 0 1 x +
    (3 * α / 2) * reciprocalTerm 2 0 x +
    (3 * (α + β)) * reciprocalTerm 2 (1 / 2) x +
    (3 * α / 2 + 3 * β) * reciprocalTerm 2 1 x

private theorem baselineCost_eq_expansion {α β x : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    weightedCost α β α 1 x 1 = baselineExpansion α β x := by
  have hx₀ := hx.1
  have hs := sub_pos.mpr hx.2
  have hroot : 0 < √(1 - x) := Real.sqrt_pos.2 hs
  rw [weightedCost_eq_scalar hα hβ hα ⟨zero_lt_one, le_rfl⟩ hx.1 hx.2 le_rfl]
  change ((8 - 2 * (1 * 1)) *
      ((α + β) * triplePositiveFactor 1 x - α * 1 / (4 * x)) +
    (8 - 2 * (1 * x)) * ((α - α) * triplePositiveFactor 1 1 + α * 1 / (4 * 1))) /
      (1 - x) = _
  unfold baselineExpansion reciprocalTerm triplePositiveFactor
  simp only [one_mul, mul_one, sub_self, zero_mul, zero_add, neg_zero, Real.rpow_zero,
    Real.rpow_neg_one]
  rw [show x ^ (-2 : ℝ) = (x ^ (2 : ℕ))⁻¹ by
    rw [Real.rpow_neg hx₀.le]
    exact congrArg Inv.inv (Real.rpow_natCast x 2)]
  rw [Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]
  rw [← Real.sq_sqrt hs.le]
  field_simp [hx₀.ne', hroot.ne']
  have hx_eq : x = 1 - (√(1 - x)) ^ 2 := by linarith [Real.sq_sqrt hs.le]
  generalize √(1 - x) = q at *
  rw [hx_eq, Real.sqrt_sq hroot.le]
  ring

private theorem baselineCost_deriv2_pos {α β x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < deriv (deriv (fun y => weightedCost α β α 1 y 1)) x := by
  let g := fun y => weightedCost α β α 1 y 1
  let u := fun y => (3 * α / 2) * deriv (reciprocalTerm 0 1) y +
    (3 * α / 2) * deriv (reciprocalTerm 2 0) y +
    (3 * (α + β)) * deriv (reciprocalTerm 2 (1 / 2)) y +
    (3 * α / 2 + 3 * β) * deriv (reciprocalTerm 2 1) y
  have hfirst : deriv g =ᶠ[𝓝 x] u := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    have ht (a p : ℝ) : HasDerivAt (reciprocalTerm a p)
        (deriv (reciprocalTerm a p) y) y :=
      (reciprocalTerm_hasDeriv hy).differentiableAt.hasDerivAt
    have hd := ((((ht 0 1).const_mul (3 * α / 2)).const_add (α / 2)).add
      ((ht 2 0).const_mul (3 * α / 2))).add
      ((ht 2 (1 / 2)).const_mul (3 * (α + β))) |>.add
      ((ht 2 1).const_mul (3 * α / 2 + 3 * β))
    have hg : g =ᶠ[𝓝 y] baselineExpansion α β := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      exact baselineCost_eq_expansion hα.le hβ.le hz
    exact (show HasDerivAt (baselineExpansion α β) (u y) y from hd)
      |>.congr_of_eventuallyEq hg |>.deriv
  have h01 := reciprocalTerm_deriv2_pos (a := 0) (p := 1)
    (by norm_num) (by norm_num) (by norm_num) hx
  have h20 := reciprocalTerm_deriv2_pos (a := 2) (p := 0)
    (by norm_num) (by norm_num) (by norm_num) hx
  have h2h := reciprocalTerm_deriv2_pos (a := 2) (p := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) hx
  have h21 := reciprocalTerm_deriv2_pos (a := 2) (p := 1)
    (by norm_num) (by norm_num) (by norm_num) hx
  have hd1 := (differentiableAt_of_deriv_ne_zero h01.ne').hasDerivAt.const_mul (3 * α / 2)
  have hd2 := (differentiableAt_of_deriv_ne_zero h20.ne').hasDerivAt.const_mul (3 * α / 2)
  have hd3 := (differentiableAt_of_deriv_ne_zero h2h.ne').hasDerivAt.const_mul (3 * (α + β))
  have hd4 := (differentiableAt_of_deriv_ne_zero h21.ne').hasDerivAt.const_mul (3 * α / 2 + 3 * β)
  change 0 < deriv (deriv g) x
  rw [(((hd1.add hd2).add hd3).add hd4).congr_of_eventuallyEq hfirst |>.deriv]
  positivity

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingOptimizerPaths (scalar_map_invertible)

private theorem analytic_product_branch {F : ℝ × (ℝ × ℝ) → ℝ × ℝ} {x a b : ℝ}
    (hF : ContDiffAt ℝ ω F (0, (x, 0)))
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : HasDerivAt (fun y : ℝ => F (0, (y, 0))) (a, 0) x)
    (hq : HasDerivAt (fun q : ℝ => F (0, (x, q))) (0, b) 0)
    {opt : ℝ → ℝ × ℝ}
    (ht : Tendsto opt (𝓝[>] (0 : ℝ)) (𝓝 (x, 0)))
    (hz : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), F (δ, opt δ) = F (0, (x, 0))) :
    ∃ branch : ℝ → ℝ × ℝ, branch 0 = (x, 0) ∧ AnalyticAt ℝ branch 0 ∧
      branch =ᶠ[𝓝[>] (0 : ℝ)] opt := by
  let L := fderiv ℝ F (0, (x, 0)) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
  have dF := (hF.differentiableAt (by simp)).hasFDerivAt
  have dL : HasFDerivAt (fun z => F (0, z)) L (x, 0) :=
    dF.comp (x, 0) (hasFDerivAt_prodMk_right 0 (x, 0))
  have he1 : L (1, 0) = (a, 0) := by
    have hd := (dL.comp x (hasFDerivAt_prodMk_left x (0 : ℝ))).hasDerivAt
    exact hd.deriv.symm.trans hx.deriv
  have he2 : L (0, 1) = (0, b) := by
    have hd := (dL.comp (0 : ℝ) (hasFDerivAt_prodMk_right x (0 : ℝ))).hasDerivAt
    exact hd.deriv.symm.trans hq.deriv
  let A := ContinuousLinearMap.toSpanSingleton ℝ a
  let B := ContinuousLinearMap.toSpanSingleton ℝ b
  obtain ⟨eA, heA⟩ := scalar_map_invertible (L := A) (by simpa [A] using ha)
  obtain ⟨eB, heB⟩ := scalar_map_invertible (L := B) (by simpa [B] using hb)
  have he : (eA.prodCongr eB : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = L := by
    apply ContinuousLinearMap.ext
    intro z
    rw [ContinuousLinearEquiv.coe_prodCongr, heA, heB]
    have hz' : z = z.1 • ((1, 0) : ℝ × ℝ) + z.2 • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    have hL := congrArg L hz'
    rw [map_add, map_smul, map_smul, he1, he2] at hL
    simpa [A, B, Prod.map, ContinuousLinearMap.toSpanSingleton_apply] using hL.symm
  have hi : L.IsInvertible := ⟨eA.prodCongr eB, he⟩
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  refine ⟨hF.implicitFunction hn hi, hF.implicitFunction_apply_self hn hi,
    (hF.contDiffAt_implicitFunction hn hi).analyticAt, ?_⟩
  have hd : Tendsto (fun δ : ℝ => (δ, opt δ)) (𝓝[>] (0 : ℝ)) (𝓝 (0, (x, 0))) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds ht
  have hm := hd.eventually (hF.eventually_apply_eq_iff_implicitFunction hn hi)
  filter_upwards [hm, hz] with δ hδ hδz
  exact hδ.mp hδz


private abbrev Param := ℝ × (ℝ × ℝ)

private def signedCost (α β : ℝ) (p : Param) : ℝ :=
  let δ := p.1
  let x := p.2.1
  let q := p.2.2
  let v := 1 - q ^ 2
  let A := scaleOneInnerCost α β x
  (8 - 2 * x) * ((A + α / (4 * v) - δ * ((1 + q) / (2 * v ^ 2))) /
    (1 - x - q ^ 2)) - 2 * A

private def innerEquation (α β : ℝ) (p : Param) : ℝ :=
  deriv (fun x => signedCost α β (p.1, (x, p.2.2))) p.2.1

private def stationary (α β : ℝ) (p : Param) : ℝ × ℝ :=
  (innerEquation α β p, p.2.2 * outerDenom α β p.2.1 p.2.2 - p.1 * outerNumer p.2.1 p.2.2)

private theorem signedCost_eq_weighted {α β δ x q : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : δ ≤ α)
    (hx : 0 < x) (hq : 0 ≤ q) (hgap : x < 1 - q ^ 2) :
    signedCost α β (δ, (x, q)) = weightedCost α β (α - δ) 1 x (1 - q ^ 2) := by
  exact (weightedCost_root_slice hα hβ hδ hx hq hgap).symm

private theorem signedCost_analytic {α β : ℝ} {p : Param}
    (hx : 0 < p.2.1) (hx₁ : p.2.1 < 1) (hgap : p.2.1 < 1 - p.2.2 ^ 2) :
    ContDiffAt ℝ ω (signedCost α β) p := by
  have hv := (hx.trans hgap).ne'
  have hg : 1 - p.2.1 - p.2.2 ^ 2 ≠ 0 := by linarith
  have hs : ContDiffAt ℝ ω (fun z : Param => √(1 - z.2.1)) p :=
    (Real.contDiffAt_sqrt (sub_pos.mpr hx₁).ne').comp p (by fun_prop)
  unfold signedCost scaleOneInnerCost triplePositiveFactor
  simp only [one_mul]
  fun_prop (disch := first | exact hg | positivity | exact fun h => hv h)

private theorem innerEquation_analytic {α β : ℝ} {p : Param}
    (hx : 0 < p.2.1) (hx₁ : p.2.1 < 1) (hgap : p.2.1 < 1 - p.2.2 ^ 2) :
    ContDiffAt ℝ ω (innerEquation α β) p := by
  let f : Param → ℝ → ℝ := fun z x => signedCost α β (z.1, (x, z.2.2))
  let g : Param → ℝ := fun z => z.2.1
  let R : Param × ℝ → Param := fun z => (z.1.1, (z.2, z.1.2.2))
  have hc : ContDiffAt ℝ ω (Function.uncurry f) (p, g p) := by
    change ContDiffAt ℝ ω (signedCost α β ∘ R) (p, g p)
    exact (signedCost_analytic (p := p) hx hx₁ hgap).comp (p, g p)
      (show ContDiffAt ℝ ω R (p, g p) by dsimp only [R]; fun_prop)
  exact (hc.fderiv (show ContDiffAt ℝ ω g p by dsimp only [g]; fun_prop) (by simp)).clm_apply
    (g := fun _ => (1 : ℝ)) contDiffAt_const

private theorem stationary_analytic {α β x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ω (stationary α β) (0, (x, 0)) := by
  have hgap : x < 1 - (0 : ℝ) ^ 2 := by simpa using hx.2
  have harg : ContDiffAt ℝ ω (fun p : Param => 1 - p.2.1) (0, (x, 0)) := by fun_prop
  have hs : ContDiffAt ℝ ω (fun p : Param => √(1 - p.2.1)) (0, (x, 0)) :=
    (Real.contDiffAt_sqrt (n := ω) (sub_pos.mpr hx.2).ne').comp (0, (x, 0)) harg
  apply (innerEquation_analytic hx.1 hx.2 hgap).prodMk
  have hx0 := hx.1
  have hr := (sub_pos.mpr hx.2).ne'
  unfold outerDenom outerNumer scaleOneInnerCost triplePositiveFactor
  simp only [one_mul]
  fun_prop (disch := first | exact hr | positivity | norm_num)

private theorem signedCost_zero_even (α β x : ℝ) :
    Function.Even (fun q : ℝ => signedCost α β (0, (x, q))) := by
  intro q
  simp [signedCost]

private theorem innerEquation_zero_even (α β x : ℝ) :
    Function.Even (fun q : ℝ => innerEquation α β (0, (x, q))) := by
  intro q
  unfold innerEquation
  apply congrArg (fun f : ℝ → ℝ => deriv f x)
  funext y
  exact signedCost_zero_even α β y q

private theorem even_deriv_zero {f : ℝ → ℝ} (he : Function.Even f) :
    deriv f 0 = 0 := by
  have hf : (fun q => f (-q)) = f := funext he
  have h := deriv_comp_neg (f := f) (x := 0)
  rw [hf, neg_zero] at h
  linarith

private theorem innerEquation_baseline {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    innerEquation α β (0, (x, 0)) = deriv (fun y => weightedCost α β α 1 y 1) x := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  simpa using signedCost_eq_weighted hα.le hβ.le hα.le hy.1 le_rfl (by simpa using hy.2)

private theorem stationary_inner_axis {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun y : ℝ => stationary α β (0, (y, 0))) (d, 0) x := by
  have hd := baselineCost_deriv2_pos hα hβ hx
  have hm : (fun y : ℝ => stationary α β (0, (y, 0))) =ᶠ[𝓝 x]
      (fun y => (deriv (fun z => weightedCost α β α 1 z 1) y, 0)) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    simp [stationary, innerEquation_baseline hα hβ hy]
  refine ⟨_, hd, ?_⟩
  exact ((differentiableAt_of_deriv_ne_zero hd.ne').hasDerivAt.prodMk
    (hasDerivAt_const x (0 : ℝ))).congr_of_eventuallyEq hm

private theorem stationary_outer_axis {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun q : ℝ => stationary α β (0, (x, q))) (0, d) 0 := by
  have hs := (innerEquation_analytic (α := α) (β := β) hx.1 hx.2
    (show x < 1 - (0 : ℝ)^2 by simpa using hx.2)).comp (0 : ℝ)
    (show ContDiffAt ℝ ω (fun q : ℝ => (0, (x, q))) 0 by fun_prop)
  have hds : DifferentiableAt ℝ (fun q : ℝ => innerEquation α β (0, (x, q))) 0 :=
    hs.differentiableAt (by simp)
  have hdx := hds.hasDerivAt
  rw [even_deriv_zero (innerEquation_zero_even α β x)] at hdx
  have hden : DifferentiableAt ℝ (outerDenom α β x) 0 := by
    unfold outerDenom
    fun_prop (disch := norm_num)
  have hd := (hasDerivAt_id (0 : ℝ)).fun_mul hden.hasDerivAt
  have hi := scaleOneInnerCost_pos hα.le hβ hx.1 hx.2
  have hpos : 0 < outerDenom α β x 0 := by
    have h1 := sub_pos.mpr hx.2
    unfold outerDenom
    norm_num
    positivity
  refine ⟨_, hpos, ?_⟩
  simpa [stationary] using hdx.prodMk hd

private theorem inner_minimizer_stationary {α β δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ : δ ≤ α) {z : ℝ × ℝ}
    (hz : z ∈ legalRatios)
    (hm : IsMinOn (fun p : ℝ × ℝ => weightedCost α β (α - δ) 1 p.1 p.2) legalRatios z) :
    innerEquation α β (δ, (z.1, √(1 - z.2))) = 0 := by
  let q := Real.sqrt (1 - z.2)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hqeq : 1 - q ^ 2 = z.2 := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hz.2.2), sub_sub_cancel]
  have hgap : z.1 < 1 - q ^ 2 := hqeq.symm ▸ hz.2.1
  have hleft := signedCost_eq_weighted hα.le hβ.le hδ hz.1 hq hgap
  rw [hqeq] at hleft
  have hmin : IsLocalMin (fun x => signedCost α β (δ, (x, q))) z.1 := by
    filter_upwards [Ioo_mem_nhds hz.1 hz.2.1] with x hx
    have hgap' : x < 1 - q ^ 2 := hqeq.symm ▸ hx.2
    have hright := signedCost_eq_weighted hα.le hβ.le hδ hx.1 hq hgap'
    rw [hqeq] at hright
    have hcost := hm (show (x, z.2) ∈ legalRatios from ⟨hx.1, hx.2, hz.2.2⟩)
    change weightedCost α β (α - δ) 1 z.1 z.2 ≤ weightedCost α β (α - δ) 1 x z.2 at hcost
    change signedCost α β (δ, (z.1, q)) ≤ signedCost α β (δ, (x, q))
    exact hleft.trans_le (hcost.trans_eq hright.symm)
  exact hmin.deriv_eq_zero

/-- Both optimal coordinates have a local analytic branch at the transition when
the outer depth is represented by the square root of its deficit. -/
theorem weighted_optimizer_root_analytic {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (opt : ℝ → ℝ × ℝ) (hopt : ∀ δ ∈ Icc (0 : ℝ) α,
      opt δ ∈ legalRatios ∧ IsMinOn
        (fun z : ℝ × ℝ => weightedCost α β (α - δ) 1 z.1 z.2) legalRatios (opt δ)) :
    ∃ branch : ℝ → ℝ × ℝ, AnalyticAt ℝ branch 0 ∧ branch 0 = ((opt 0).1, 0) ∧
      branch =ᶠ[𝓝[>] (0 : ℝ)] fun δ => ((opt δ).1, Real.sqrt (1 - (opt δ).2)) := by
  let z₀ := opt 0
  let x₀ := z₀.1
  let S := fun δ => ((opt δ).1, √(1 - (opt δ).2))
  have hm₀ := hopt 0 ⟨le_rfl, hα.le⟩
  have hv₀ : z₀.2 = 1 := by
    have h := hm₀
    rw [sub_zero] at h
    exact (weighted_outer_endpoint_criterion hα.le hβ hα.le).2.1.mpr le_rfl
      1 ⟨zero_lt_one, le_rfl⟩ z₀ h
  have hx₀ : x₀ ∈ Ioo (0 : ℝ) 1 := ⟨hm₀.1.1, hm₀.1.2.1.trans_le hm₀.1.2.2⟩
  have hzero : stationary α β (0, (x₀, 0)) = 0 := by
    have hi := inner_minimizer_stationary hα hβ hα.le hm₀.1 hm₀.2
    change innerEquation α β (0, (x₀, √(1 - z₀.2))) = 0 at hi
    rw [hv₀, sub_self, Real.sqrt_zero] at hi
    simp [stationary, hi]
  have hactual : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), stationary α β (δ, S δ) = 0 := by
    filter_upwards [weighted_optimal_right_parameters hα] with δ hδ
    have hm := hopt δ ⟨hδ.1.le, hδ.2⟩
    have hi := inner_minimizer_stationary hα hβ hδ.2 hm.1 hm.2
    have ho := weighted_outer_root_stationary hα.le hβ hδ hm.1 hm.2
    exact Prod.ext hi (sub_eq_zero.mpr ho)
  have ht := weighted_optimizer_tendsto hα hβ hopt
  have hxT : Tendsto (fun δ => (opt δ).1) (𝓝[>] (0 : ℝ)) (𝓝 x₀) :=
    continuous_fst.continuousAt.tendsto.comp ht
  have hvT : Tendsto (fun δ => (opt δ).2) (𝓝[>] (0 : ℝ)) (𝓝 z₀.2) :=
    continuous_snd.continuousAt.tendsto.comp ht
  have hdT : Tendsto (fun δ => 1 - (opt δ).2) (𝓝[>] (0 : ℝ)) (𝓝 (1 - z₀.2)) :=
    tendsto_const_nhds.sub hvT
  have hqT : Tendsto (fun δ => √(1 - (opt δ).2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [hv₀, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hdT
  obtain ⟨a, ha, hdx⟩ := stationary_inner_axis hα hβ hx₀
  obtain ⟨b, hb, hdq⟩ := stationary_outer_axis hα hβ hx₀
  obtain ⟨P, hp₀, hp, he⟩ :=
    analytic_product_branch (stationary_analytic hx₀) ha.ne' hb.ne' hdx hdq (hxT.prodMk_nhds hqT)
      (by simpa [hzero] using hactual)
  exact ⟨P, hp, hp₀, he⟩

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionQuadratic
