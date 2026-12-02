/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanThreeTailThreshold
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanThreeTailThreshold
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.SpecialFunctions.Sqrt]
   utility: none
   digest: Find the sharp singularity threshold for three depths ending at one. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanConfluentFirstDepth
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The confluent coefficient for the last two depths `a, 1` has a quadratic
sign test in the coordinate `√(1-a)`. This determines the exact boundary at
which a distinct singular first depth exists. -/

set_option autoImplicit false

open Polynomial Set

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanThreeTailThreshold

open D5.S3.Analytic.ShiftedXiPoisson.NymanConfluentFirstDepth (confluent_fixed_tail)
open D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples (kernel kernel_formula)

private theorem kernel_derivative {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt kernel (-(1 / (√(1-a) * (1-√(1-a))^3))) a := by
  let s := √(1-a)
  have hs : 0 < s := Real.sqrt_pos.2 (sub_pos.2 ha.2)
  have hs₂ : s^2 = 1-a := Real.sq_sqrt (sub_nonneg.2 ha.2.le)
  have hsOne : 0 < 1-s := by nlinarith [ha.1]
  have hsqrt := ((hasDerivAt_const a (1 : ℝ)).sub (hasDerivAt_id a)).sqrt
    (sub_ne_zero.2 ha.2.ne')
  have hd := (((hasDerivAt_const a (1 : ℝ)).sub hsqrt).pow 2).inv
    (pow_ne_zero 2 hsOne.ne')
  have hfun :
      (fun x : ℝ => ((1-√(1-x))^2)⁻¹) =ᶠ[nhds a] kernel := by
    filter_upwards [Ioo_mem_nhds ha.1 ha.2] with x hx
    have hxs := Real.sqrt_nonneg (1-x)
    have hxs₂ := Real.sq_sqrt (sub_nonneg.2 hx.2.le)
    have hxOne : 1-√(1-x) ≠ 0 := by
      have : 0 < 1-√(1-x) := by nlinarith [hx.1]
      exact this.ne'
    have hproduct : (1+√(1-x)) * (1-√(1-x)) = x := by nlinarith
    rw [kernel_formula ⟨hx.1, hx.2.le⟩]
    field_simp [hx.1.ne', hxOne]
    calc
      x^2 = ((1+√(1-x)) * (1-√(1-x)))^2 := by rw [hproduct]
      _ = _ := by ring
  apply HasDerivAt.congr_of_eventuallyEq _ hfun.symm
  convert hd using 1
  · rfl
  · change -(1 / (s * (1-s)^3)) = -(2 * (1-s) ^ (2-1) * (0-(0-1) / (2*s))) /
      ((1-s)^2)^2
    norm_num
    field_simp [hs.ne', hsOne.ne']

private theorem collision_value {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    let s := √(1-a)
    deriv (fun x => kernel x / (x-1)) a + kernel 1 / (1-a)^2 =
      (3*s-1-s^2) / (s^3 * (1-s)^3) := by
  dsimp only
  let s := √(1-a)
  have hs : 0 < s := Real.sqrt_pos.2 (sub_pos.2 ha.2)
  have hs₂ : s^2 = 1-a := Real.sq_sqrt (sub_nonneg.2 ha.2.le)
  have hsOne : 0 < 1-s := by nlinarith [ha.1]
  have hquot : deriv (fun x => kernel x / (x-1)) a =
      ((-(1 / (s * (1-s)^3))) * (a-1) - kernel a) / (a-1)^2 := by
    simpa only [id_eq, mul_one] using
      ((kernel_derivative ha).fun_div ((hasDerivAt_id a).sub_const 1)
        (sub_ne_zero.2 ha.2.ne)).deriv
  rw [hquot, kernel_formula ⟨ha.1, ha.2.le⟩, kernel_formula (r := 1) (by norm_num)]
  norm_num only [sub_self, Real.sqrt_zero, add_zero, one_pow, div_one]
  change ((-(1 / (s * (1-s)^3))) * (a-1) - (1+s)^2 / a^2) / (a-1)^2 +
    1 / (1-a)^2 = (3*s-1-s^2) / (s^3 * (1-s)^3)
  have haDif : a - 1 = -s^2 := by linarith
  have hformula : (1+s)^2 / a^2 = 1 / (1-s)^2 := by
    have hproduct : (1+s)*(1-s) = a := by linarith [hs₂]
    field_simp [ha.1.ne', hsOne.ne']
    calc
      (1+s)^2 * (1-s)^2 = ((1+s)*(1-s))^2 := by ring
      _ = a^2 := by rw [hproduct]
  rw [hformula, haDif, ← hs₂]
  field_simp [hs.ne', hsOne.ne']
  ring

private theorem collision_negative_iff {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    let s := √(1-a)
    (3*s-1-s^2) / (s^3 * (1-s)^3) < 0 ↔ (3*√(5 : ℝ)-5)/2 < a := by
  dsimp only
  let s := √(1-a)
  let c := (3-√(5 : ℝ))/2
  have hs : 0 < s := Real.sqrt_pos.2 (sub_pos.2 ha.2)
  have hs₂ : s^2 = 1-a := Real.sq_sqrt (sub_nonneg.2 ha.2.le)
  have hsOne : 0 < 1-s := by nlinarith [ha.1]
  have hr₂ : (√(5 : ℝ))^2 = 5 := Real.sq_sqrt (by norm_num)
  have hr : 0 ≤ √(5 : ℝ) := Real.sqrt_nonneg _
  have hc : 0 < c := by dsimp [c]; nlinarith
  have hcOne : c < 1 := by dsimp [c]; nlinarith
  have hfactor : 3*s-1-s^2 = (s-c) * (3-s-c) := by
    dsimp [c]
    nlinarith only [hr₂]
  have hcut : (3*√(5 : ℝ)-5)/2 = 1-c^2 := by
    dsimp [c]
    nlinarith only [hr₂]
  have hden : 0 < s^3 * (1-s)^3 := by positivity
  have hfactorPos : 0 < 3-s-c := by linarith
  change (3*s-1-s^2) / (s^3 * (1-s)^3) < 0 ↔ (3*√(5 : ℝ)-5)/2 < a
  simp only [div_neg_iff, hden, not_lt_of_gt hden, and_false, and_true, false_or, hfactor,
    mul_neg_iff, hfactorPos, not_lt_of_gt hfactorPos, sub_neg, hcut]
  rw [show 1-c^2 < a ↔ s^2 < c^2 by constructor <;> intro h <;> linarith only [hs₂, h]]
  exact (sq_lt_sq₀ hs.le hc.le).symm

/-- The sharp middle-depth threshold for three distinct nodes ending at one.
At the threshold itself every admissible coefficient is strictly positive. -/
theorem singular_first_depth_iff {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    let D (t : ℝ) := (Lagrange.interpolate (insert t {a, 1} : Finset ℝ) id kernel).coeff 2
    let cutoff := (3*√(5 : ℝ)-5)/2
    ((∃! t, t ∈ Ioo (0 : ℝ) a ∧ D t = 0) ↔ cutoff < a) ∧
      ((∀ t ∈ Ioo (0 : ℝ) a, 0 < D t) ↔ a ≤ cutoff) := by
  dsimp only
  have hnot : a ∉ ({1} : Finset ℝ) := by simpa using ha.2.ne
  have hcard : (insert a ({1} : Finset ℝ)).card = 2 := by simp [hnot]
  have hTail : ∀ b ∈ ({1} : Finset ℝ), a < b ∧ b ≤ 1 := by simpa using ha.2
  have hClass := confluent_fixed_tail ({1} : Finset ℝ) ha hTail
    (by rw [hcard]; exact ⟨1, by norm_num⟩)
  dsimp only at hClass
  simp only [hcard, Finset.prod_singleton, Finset.sum_singleton, Finset.erase_singleton,
    Finset.prod_empty, mul_one] at hClass
  rw [collision_value ha] at hClass
  have hUnique := hClass.2.1.trans (collision_negative_iff ha)
  refine ⟨hUnique, ⟨?_, ?_⟩⟩
  · intro hPositive
    apply le_of_not_gt
    intro hAbove
    obtain ⟨t, ⟨ht, hzero⟩, _⟩ := hUnique.mpr hAbove
    exact (hPositive t ht).ne' hzero
  · intro hBelow
    exact hClass.2.2 <| le_of_not_gt fun hn =>
      not_lt_of_ge hBelow ((collision_negative_iff ha).mp hn)

end D5.S3.Analytic.ShiftedXiPoisson.NymanThreeTailThreshold
