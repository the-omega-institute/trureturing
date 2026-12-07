/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingQuadratic
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingQuadratic
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Determine the sharp quadratic displacement of the optimal three-reading ratio. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingSlope
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingScaleOrder

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingQuadratic

open AnchoredOptimalSampling (threeDesignCost)
open AnchoredSamplingUniqueness (legalRatios)
open AnchoredSamplingRatioThreshold (threshold original_cost_threshold)
open AnchoredSamplingSlope (displacement quotient_formula)

private def OriginalMinimizer (t : ℝ) (z : ℝ × ℝ) : Prop :=
  z ∈ legalRatios ∧ IsMinOn (fun p : ℝ × ℝ => threeDesignCost t p.1 p.2) legalRatios z

private noncomputable def root (t x : ℝ) : ℝ := Real.sqrt (1 - t * x)

/-- The displacement normalized after subtracting the sharp first-order term. -/
noncomputable def quadraticDisplacement (z : ℝ → ℝ × ℝ) (t : ℝ) : ℝ :=
  (((z t).1 - 2 / 3) - (5 / 324) * t) / t ^ 2

private noncomputable def linearFactor (x : ℝ) : ℝ :=
  23 / 72 + (x - 2 / 3) * (10 - (x - 2 / 3)) / 24

private noncomputable def radicalTerm (x s : ℝ) : ℝ :=
  x ^ 2 * (x ^ 2 + 8 * x - 5) / (24 * (1 + s) ^ 2)

private theorem scale_eventually_admissible :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioc (0 : ℝ) 1 := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  exact ⟨ht.1, ht.2.le⟩

private theorem data {z : ℝ → ℝ × ℝ} {t : ℝ} (ht : t ∈ Ioc 0 1)
    (hz : ∀ t ∈ Ioc (0 : ℝ) 1, OriginalMinimizer t (z t)) :
    (z t).2 = 1 ∧ (z t).1 ∈ Ioo (2 / 3) (5 / 7) ∧ threshold (z t).1 = t := by
  obtain ⟨hy, hx, hcmp⟩ := original_cost_threshold ht (hz t ht).1 (hz t ht).2
  exact ⟨hy, hx, (hcmp _ ⟨hx.1.le, hx.2.le⟩).2.mp rfl⟩

/-- The exact decomposition into two terms with controlled order. -/
private theorem decomposition {z : ℝ → ℝ × ℝ} {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1)
    (hz : ∀ t ∈ Ioc (0 : ℝ) 1, OriginalMinimizer t (z t)) :
    quadraticDisplacement z t =
      (23 / 72 + ((z t).1 - 2 / 3) * (10 - ((z t).1 - 2 / 3)) / 24) *
          displacement z t +
        (z t).1 ^ 2 * ((z t).1 ^ 2 + 8 * (z t).1 - 5) /
          (24 * (1 + Real.sqrt (1 - t * (z t).1)) ^ 2) := by
  obtain ⟨_, hx, heq⟩ := data ht hz
  let x := (z t).1
  let s := root t x
  let q := displacement z t
  have hq : q = x * (4 - 10 * (1 - x) - (1 - x) ^ 2 * s) / (12 * (1 + s)) :=
    quotient_formula ht hx heq
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hs2 : s ^ 2 = 1 - t * x :=
    Real.sq_sqrt (by linarith [mul_le_of_le_one_left hx0 ht.2, hx.2])
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hspos : 0 < 1 + s := by linarith
  have hxq : x - 2 / 3 = t * q := by
    dsimp [q, displacement, x]
    field_simp [ht.1.ne']
  have hQ : quadraticDisplacement z t = (q - 5 / 324) / t := by
    dsimp [quadraticDisplacement, q, displacement]
    field_simp [ht.1.ne']
  have hrat : (1 - s) / t = x / (1 + s) := by
    apply (div_eq_div_iff ht.1.ne' hspos.ne').2
    nlinarith only [hs2]
  have hsplit : q - 5 / 324 = linearFactor x * (x - 2 / 3) +
      x * (x ^ 2 + 8 * x - 5) * (1 - s) / (24 * (1 + s)) := by
    rw [hq]
    unfold linearFactor
    field_simp [hspos.ne']
    ring
  change quadraticDisplacement z t = linearFactor x * q + radicalTerm x s
  calc
    quadraticDisplacement z t = (q - 5 / 324) / t := hQ
    _ = linearFactor x * q + (x * (x ^ 2 + 8 * x - 5) / (24 * (1 + s))) * ((1 - s) / t) := by
      rw [hsplit, hxq]
      field_simp [ht.1.ne', hspos.ne']
    _ = linearFactor x * q + radicalTerm x s := by
      rw [hrat]
      unfold radicalTerm
      field_simp [hspos.ne']

private theorem quotient_strictMono {z : ℝ → ℝ × ℝ}
    (hz : ∀ t ∈ Ioc (0 : ℝ) 1, OriginalMinimizer t (z t)) :
    StrictMonoOn (quadraticDisplacement z) (Ioc (0 : ℝ) 1) := by
  have hz' : ∀ t ∈ Ioc (0 : ℝ) 1, z t ∈ legalRatios ∧
      IsMinOn (fun p : ℝ × ℝ => threeDesignCost t p.1 p.2) legalRatios (z t) := by
    intro t ht
    exact hz t ht
  obtain ⟨_, hqmono, _, _⟩ :=
    D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingSlope.original_minimizer_sharp_slope z hz'
  intro t₁ ht₁ t₂ ht₂ h₁₂
  obtain ⟨_, hx₁, _⟩ := data ht₁ hz
  obtain ⟨_, hx₂, _⟩ := data ht₂ hz
  let x₁ := (z t₁).1
  let x₂ := (z t₂).1
  let s₁ := root t₁ x₁
  let s₂ := root t₂ x₂
  let q₁ := displacement z t₁
  let q₂ := displacement z t₂
  have hx₁' : x₁ ∈ Ioo (2 / 3) (5 / 7) := by simpa [x₁] using hx₁
  have hx₂' : x₂ ∈ Ioo (2 / 3) (5 / 7) := by simpa [x₂] using hx₂
  have hq₁₂ : q₁ < q₂ := by
    simpa [q₁, q₂] using hqmono ht₁ ht₂ h₁₂
  have hq₁pos : 0 < q₁ := by
    dsimp [q₁, displacement, x₁]
    exact div_pos (by linarith [hx₁'.1]) ht₁.1
  have hx₁₂ : x₁ < x₂ :=
    AnchoredSamplingScaleOrder.three_anchored_optima_strictly_ordered ht₁.1 h₁₂ ht₂.2
      (hz t₁ ht₁).1 (hz t₂ ht₂).1 (hz t₁ ht₁).2 (hz t₂ ht₂).2
  have hx₁0 : 0 < x₁ := by linarith [hx₁'.1]
  have hx₂0 : 0 < x₂ := hx₁0.trans hx₁₂
  have hprod : t₁ * x₁ < t₂ * x₂ := mul_lt_mul h₁₂ hx₁₂.le hx₁0 ht₂.1.le
  have hs₂₁ : s₂ < s₁ := by
    have hrad : 0 ≤ 1 - t₂ * x₂ := by
      linarith [mul_le_of_le_one_left hx₂0.le ht₂.2, hx₂'.2]
    have hsqrt : Real.sqrt (1 - t₂ * x₂) < Real.sqrt (1 - t₁ * x₁) :=
      Real.sqrt_lt_sqrt hrad (by linarith only [hprod])
    change Real.sqrt (1 - t₂ * x₂) < Real.sqrt (1 - t₁ * x₁)
    exact hsqrt
  have hs₁0 : 0 ≤ s₁ := by dsimp [s₁, root]; exact Real.sqrt_nonneg _
  have hs₂0 : 0 ≤ s₂ := by dsimp [s₂, root]; exact Real.sqrt_nonneg _
  have hA₁₂ : linearFactor x₁ < linearFactor x₂ := by
    have hfac : 0 < 10 - (x₁ - 2 / 3) - (x₂ - 2 / 3) := by
      linarith [hx₁'.2, hx₂'.2]
    have hdiff : linearFactor x₂ - linearFactor x₁ =
        (x₂ - x₁) * (10 - (x₁ - 2 / 3) - (x₂ - 2 / 3)) / 24 := by
      dsimp [linearFactor]
      ring
    have hpos : 0 < (x₂ - x₁) *
        (10 - (x₁ - 2 / 3) - (x₂ - 2 / 3)) :=
      mul_pos (by linarith) hfac
    linarith [hdiff]
  have hA₁pos : 0 < linearFactor x₁ := by
    dsimp [linearFactor]
    have hd : 0 < x₁ - 2 / 3 := by linarith [hx₁'.1]
    have hu : 0 < 10 - (x₁ - 2 / 3) := by linarith [hx₁'.2]
    positivity
  have hA₂pos : 0 < linearFactor x₂ := lt_trans hA₁pos hA₁₂
  have hAq : linearFactor x₁ * q₁ < linearFactor x₂ * q₂ := by
    calc
      linearFactor x₁ * q₁ < linearFactor x₂ * q₁ := mul_lt_mul_of_pos_right hA₁₂ hq₁pos
      _ < linearFactor x₂ * q₂ := mul_lt_mul_of_pos_left hq₁₂ hA₂pos
  have hP₁pos : 0 < x₁ ^ 2 + 8 * x₁ - 5 := by
    have hd : 0 ≤ x₁ - 2 / 3 := by linarith [hx₁'.1]
    nlinarith [sq_nonneg (x₁ - 2 / 3)]
  have hP₂pos : 0 < x₂ ^ 2 + 8 * x₂ - 5 := by
    have hd : 0 ≤ x₂ - 2 / 3 := by linarith [hx₂'.1]
    nlinarith [sq_nonneg (x₂ - 2 / 3)]
  have hP₁₂ : x₁ ^ 2 + 8 * x₁ - 5 < x₂ ^ 2 + 8 * x₂ - 5 := by
    have hfac : 0 < x₂ + x₁ + 8 := by linarith [hx₁'.1, hx₂'.1]
    have hdiff : (x₂ ^ 2 + 8 * x₂ - 5) -
        (x₁ ^ 2 + 8 * x₁ - 5) = (x₂ - x₁) * (x₂ + x₁ + 8) := by ring
    have hpos : 0 < (x₂ - x₁) * (x₂ + x₁ + 8) := mul_pos (by linarith) hfac
    linarith [hdiff]
  have hsq₁₂ : x₁ ^ 2 < x₂ ^ 2 := by
    have hfac : 0 < x₂ + x₁ := by linarith [hx₁'.1, hx₂'.1]
    have hdiff : x₂ ^ 2 - x₁ ^ 2 = (x₂ - x₁) * (x₂ + x₁) := by ring
    have hpos : 0 < (x₂ - x₁) * (x₂ + x₁) := mul_pos (by linarith) hfac
    linarith [hdiff]
  have hN₁₂ : x₁ ^ 2 * (x₁ ^ 2 + 8 * x₁ - 5) <
      x₂ ^ 2 * (x₂ ^ 2 + 8 * x₂ - 5) := by
    calc
      x₁ ^ 2 * (x₁ ^ 2 + 8 * x₁ - 5) <
          x₂ ^ 2 * (x₁ ^ 2 + 8 * x₁ - 5) :=
        mul_lt_mul_of_pos_right hsq₁₂ hP₁pos
      _ < x₂ ^ 2 * (x₂ ^ 2 + 8 * x₂ - 5) :=
        mul_lt_mul_of_pos_left hP₁₂ (sq_pos_of_pos hx₂0)
  have hden₂₁ : 24 * (1 + s₂) ^ 2 < 24 * (1 + s₁) ^ 2 := by
    have hpos : 0 < (s₁ - s₂) * (2 + s₁ + s₂) :=
      mul_pos (by linarith) (by linarith [hs₁0, hs₂0])
    nlinarith [hpos]
  have hden₁pos : 0 < 24 * (1 + s₁) ^ 2 := by positivity
  have hden₂pos : 0 < 24 * (1 + s₂) ^ 2 := by positivity
  have hB₁₂ : radicalTerm x₁ s₁ < radicalTerm x₂ s₂ := by
    dsimp [radicalTerm]
    apply (div_lt_div_iff₀ hden₁pos hden₂pos).2
    calc
      x₁ ^ 2 * (x₁ ^ 2 + 8 * x₁ - 5) * (24 * (1 + s₂) ^ 2) <
          x₂ ^ 2 * (x₂ ^ 2 + 8 * x₂ - 5) * (24 * (1 + s₂) ^ 2) :=
        mul_lt_mul_of_pos_right hN₁₂ hden₂pos
      _ < x₂ ^ 2 * (x₂ ^ 2 + 8 * x₂ - 5) * (24 * (1 + s₁) ^ 2) :=
        mul_lt_mul_of_pos_left hden₂₁
          (mul_pos (sq_pos_of_pos hx₂0) hP₂pos)
  have hdec₁ : quadraticDisplacement z t₁ = linearFactor x₁ * q₁ + radicalTerm x₁ s₁ := by
    simpa [linearFactor, radicalTerm, x₁, s₁, q₁, root] using decomposition ht₁ hz
  have hdec₂ : quadraticDisplacement z t₂ = linearFactor x₂ * q₂ + radicalTerm x₂ s₂ := by
    simpa [linearFactor, radicalTerm, x₂, s₂, q₂, root] using decomposition ht₂ hz
  calc
    quadraticDisplacement z t₁ = linearFactor x₁ * q₁ + radicalTerm x₁ s₁ := hdec₁
    _ < linearFactor x₂ * q₂ + radicalTerm x₂ s₂ := add_lt_add hAq hB₁₂
    _ = quadraticDisplacement z t₂ := hdec₂.symm


private theorem quotient_tendsto {z : ℝ → ℝ × ℝ}
    (hz : ∀ t ∈ Ioc (0 : ℝ) 1, OriginalMinimizer t (z t)) :
    Tendsto (quadraticDisplacement z) (𝓝[>] (0 : ℝ)) (𝓝 (199 / 23328)) := by
  let l := 𝓝[>] (0 : ℝ)
  let x : ℝ → ℝ := fun t => (z t).1
  have hq : Tendsto (displacement z) l (𝓝 (5 / 324)) :=
    (AnchoredSamplingSlope.original_minimizer_sharp_slope z hz).2.2.1
  have ht : Tendsto (fun t : ℝ => t) l (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hx : Tendsto x l (𝓝 (2 / 3)) := by
    have h := (ht.mul hq).const_add (2 / 3)
    have he : Tendsto (fun t => 2 / 3 + t * displacement z t) l (𝓝 (2 / 3)) := by
      simpa using h
    apply he.congr'
    filter_upwards [scale_eventually_admissible] with t ht'
    dsimp [x, displacement]
    field_simp [ht'.1.ne']
    ring
  have hs : Tendsto (fun t => root t (x t)) l (𝓝 1) := by
    simpa [root] using ((ht.mul hx).const_sub 1).sqrt
  have hgap := hx.sub_const (2 / 3)
  have hA := ((hgap.mul (hgap.const_sub 10)).div_const 24).const_add (23 / 72)
  have hN := (hx.pow 2).mul (((hx.pow 2).add (hx.const_mul 8)).sub_const 5)
  have hden := ((hs.const_add 1).pow 2).const_mul 24
  have hlimit := (hA.mul hq).add (hN.div hden (by norm_num))
  have hexp : Tendsto (fun t => linearFactor (x t) * displacement z t + radicalTerm (x t) (root t (x t)))
      l (𝓝 (199 / 23328)) := by
    change Tendsto (fun t => linearFactor (x t) * displacement z t + radicalTerm (x t) (root t (x t))) l
      (𝓝 (linearFactor (2 / 3) * (5 / 324) + radicalTerm (2 / 3) 1)) at hlimit
    rwa [show linearFactor (2 / 3) * (5 / 324) + radicalTerm (2 / 3) 1 = (199 / 23328 : ℝ) by
      norm_num [linearFactor, radicalTerm]] at hlimit
  apply hexp.congr'
  filter_upwards [scale_eventually_admissible] with t ht'
  simpa [linearFactor, radicalTerm, root, x] using (decomposition ht' hz).symm

private theorem quotient_sharp {z : ℝ → ℝ × ℝ}
    (hz : ∀ t ∈ Ioc (0 : ℝ) 1, OriginalMinimizer t (z t)) :
    (∀ t ∈ Ioc (0 : ℝ) 1, 2 / 3 + (5 / 324) * t + (199 / 23328) * t ^ 2 < (z t).1) ∧
    IsGreatest {c : ℝ | ∀ t ∈ Ioc (0 : ℝ) 1, 2 / 3 + (5 / 324) * t + c * t ^ 2 ≤ (z t).1}
      (199 / 23328) := by
  have hmono := quotient_strictMono hz
  have hlimit := quotient_tendsto hz
  have hlower : ∀ t ∈ Ioc (0 : ℝ) 1, 2 / 3 + (5 / 324) * t +
      (199 / 23328) * t ^ 2 < (z t).1 := by
    intro t ht
    have hhalf : t / 2 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hle : 199 / 23328 ≤ quadraticDisplacement z (t / 2) := by
      apply le_of_tendsto hlimit
      filter_upwards [Ioo_mem_nhdsGT hhalf.1] with u hu
      exact (hmono ⟨hu.1, hu.2.le.trans hhalf.2⟩ hhalf hu.2).le
    have hlt := hle.trans_lt (hmono hhalf ht (by linarith [ht.1]))
    have hk := (lt_div_iff₀ (sq_pos_of_pos ht.1)).mp hlt
    linarith only [hk]
  refine ⟨hlower, ⟨fun t ht => (hlower t ht).le, ?_⟩⟩
  intro c hc
  apply ge_of_tendsto hlimit
  filter_upwards [scale_eventually_admissible] with t ht
  exact (le_div_iff₀ (sq_pos_of_pos ht.1)).2 (by linarith only [hc t ht])


/-- The sharp quadratic lower bound for minimizers of the original inverse sampling norm. -/
theorem original_minimizer_sharp_quadratic (z : ℝ → ℝ × ℝ)
    (hz : ∀ t ∈ Ioc (0 : ℝ) 1, z t ∈ legalRatios ∧
      IsMinOn (fun p : ℝ × ℝ => threeDesignCost t p.1 p.2) legalRatios (z t)) :
    let q := quadraticDisplacement z
    StrictMonoOn q (Ioc (0 : ℝ) 1) ∧
    Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 (199 / 23328)) ∧
    (∀ t ∈ Ioc (0 : ℝ) 1, 2 / 3 + (5 / 324) * t + (199 / 23328) * t ^ 2 < (z t).1) ∧
    IsGreatest {c : ℝ | ∀ t ∈ Ioc (0 : ℝ) 1, 2 / 3 + (5 / 324) * t + c * t ^ 2 ≤ (z t).1}
      (199 / 23328) :=
  ⟨quotient_strictMono hz, quotient_tendsto hz, quotient_sharp hz⟩

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingQuadratic
