/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionQuadratic
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionQuadratic
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.LocalExtr.Basic]
   utility: none
   digest: The scale-one outer-depth deficit grows quadratically below the anchor tolerance. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The quadratic weighted outer-depth transition

Compact sublevels separate admissible minimizers from node collisions. Stationarity
in the square-root outer coordinate determines the leading displacement.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionQuadratic

open Filter Metric Set
open scoped Topology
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

private theorem weighted_outer_root_stationary {α β δ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 < β) (hδ : δ ∈ Ioc 0 α) {z : ℝ × ℝ}
    (hz : z ∈ legalRatios)
    (hm : IsMinOn (fun u : ℝ × ℝ => weightedCost α β (α - δ) 1 u.1 u.2) legalRatios z) :
    let x := z.1
    let q := Real.sqrt (1 - z.2)
    let A := scaleOneInnerCost α β x
    q * (α * (1 - x - q ^ 2) / (2 * (1 - q ^ 2) ^ 2) +
      2 * (A + α / (4 * (1 - q ^ 2)))) =
    δ * ((1 + q) * (1 + 3 * q) * (1 - x - q ^ 2) / (2 * (1 - q ^ 2) ^ 3) +
      2 * q * ((1 + q) / (2 * (1 - q ^ 2) ^ 2))) := by
  dsimp only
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
  let D := fun p : ℝ × ℝ =>
    α * (1 - p.1 - p.2 ^ 2) / (2 * (1 - p.2 ^ 2) ^ 2) +
      2 * (scaleOneInnerCost α β p.1 + α / (4 * (1 - p.2 ^ 2)))
  let N := fun p : ℝ × ℝ =>
    (1 + p.2) * (1 + 3 * p.2) * (1 - p.1 - p.2 ^ 2) / (2 * (1 - p.2 ^ 2) ^ 3) +
      2 * p.2 * ((1 + p.2) / (2 * (1 - p.2 ^ 2) ^ 2))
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
    unfold D scaleOneInnerCost triplePositiveFactor
    fun_prop (disch := simp [hx₀.ne'])
  have hNc : ContinuousAt N (x₀, 0) := by
    unfold N
    fun_prop (disch := norm_num)
  have hD : Tendsto (fun δ => D (x δ, q δ)) (𝓝[>] (0 : ℝ)) (𝓝 (D (x₀, 0))) :=
    hDc.tendsto.comp hpair
  have hN : Tendsto (fun δ => N (x δ, q δ)) (𝓝[>] (0 : ℝ)) (𝓝 (N (x₀, 0))) :=
    hNc.tendsto.comp hpair
  have hD₀ : D (x₀, 0) = (4 * A₀ + α * (2 - x₀)) / 2 := by
    dsimp only [D, A₀]
    norm_num
    ring
  have hN₀ : N (x₀, 0) = (1 - x₀) / 2 := by norm_num [N]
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

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionQuadratic
