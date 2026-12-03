/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanVariableTailThreshold
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanVariableTailThreshold
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.SpecialFunctions.Sqrt]
   utility: none
   digest: Classify all fixed tails of three positive Nyman sampling depths. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanConfluentFirstDepth
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The explicit confluent coefficient gives a sharp middle-depth cutoff
for every last depth. A singular grid is feasible for some middle depth
exactly when the last depth exceeds fifteen sixteenths. -/

set_option autoImplicit false

open Polynomial Set

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanVariableTailThreshold

open D5.S3.Analytic.ShiftedXiPoisson.NymanConfluentFirstDepth (confluent_fixed_tail)
open D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples (kernel kernel_formula)

private theorem kernel_reciprocal {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    kernel r = ((1-√(1-r))^2)⁻¹ := by
  let s := √(1-r)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs₂ : s^2 = 1-r := Real.sq_sqrt (sub_nonneg.2 hr.2)
  have hsOne : 0 < 1-s := by nlinarith [hr.1]
  have hp : (1+s)*(1-s) = r := by nlinarith only [hs₂]
  rw [kernel_formula hr]
  change (1+s)^2 / r^2 = ((1-s)^2)⁻¹
  field_simp [hr.1.ne', hsOne.ne']
  calc
    (1+s)^2 * (1-s)^2 = ((1+s)*(1-s))^2 := by ring
    _ = r^2 := by rw [hp]

private theorem quotient_derivative {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hab : a < b) :
    let p := √(1-a)
    deriv (fun x => kernel x / (x-b)) a =
      ((-(1 / (p*(1-p)^3))) * (a-b) - kernel a) / (a-b)^2 := by
  dsimp only
  let p := √(1-a)
  have hp : 0 < p := Real.sqrt_pos.2 (sub_pos.2 ha.2)
  have hp₂ : p^2 = 1-a := Real.sq_sqrt (sub_nonneg.2 ha.2.le)
  have hpOne : 0 < 1-p := by nlinarith [ha.1]
  have hsqrt := ((hasDerivAt_const a (1 : ℝ)).sub (hasDerivAt_id a)).sqrt
    (sub_ne_zero.2 ha.2.ne')
  have hInv := (((hasDerivAt_const a (1 : ℝ)).sub hsqrt).pow 2).inv
    (pow_ne_zero 2 hpOne.ne')
  have hEq : kernel =ᶠ[nhds a] (fun x : ℝ => ((1-√(1-x))^2)⁻¹) := by
    filter_upwards [Ioo_mem_nhds ha.1 ha.2] with x hx
    exact kernel_reciprocal ⟨hx.1, hx.2.le⟩
  have hKernel : HasDerivAt kernel (-(1 / (p*(1-p)^3))) a := by
    apply HasDerivAt.congr_of_eventuallyEq _ hEq
    convert hInv using 1
    · rfl
    · change -(1 / (p*(1-p)^3)) = -(2 * (1-p) ^ (2-1) * (0-(0-1)/(2*p))) /
          ((1-p)^2)^2
      norm_num
      field_simp [hp.ne', hpOne.ne']
  simpa only [id_eq, mul_one] using
    (hKernel.fun_div ((hasDerivAt_id a).sub_const b) (sub_ne_zero.2 hab.ne)).deriv

set_option maxRecDepth 2048 in
private theorem collision_value {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) b) (hb : b ≤ 1) :
    let p := √(1-a)
    let q := √(1-b)
    deriv (fun x => kernel x / (x-b)) a + kernel b / (b-a)^2 =
      (-1+3*p+2*q-(p+q)^2) / (p*(1-p)^3*(1-q)^2*(p+q)^2) := by
  dsimp only
  let p := √(1-a)
  let q := √(1-b)
  have haOne := ha.2.trans_le hb
  have hbPos := ha.1.trans ha.2
  have hp : 0 < p := Real.sqrt_pos.2 (sub_pos.2 haOne)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hp₂ : p^2 = 1-a := Real.sq_sqrt (sub_nonneg.2 haOne.le)
  have hq₂ : q^2 = 1-b := Real.sq_sqrt (sub_nonneg.2 hb)
  have hpOne : 0 < 1-p := by nlinarith [ha.1]
  have hqOne : 0 < 1-q := by nlinarith [hbPos]
  have hqp : q < p := (sq_lt_sq₀ hq hp.le).mp (by linarith only [hp₂, hq₂, ha.2])
  have hAdd : 0 < p+q := add_pos_of_pos_of_nonneg hp hq
  have hDiff : b-a = (p-q)*(p+q) := by nlinarith only [hp₂, hq₂]
  have hDiff' : a-b = -((p-q)*(p+q)) := by linarith only [hDiff]
  rw [quotient_derivative ⟨ha.1, haOne⟩ ha.2, kernel_reciprocal ⟨ha.1, haOne.le⟩,
    kernel_reciprocal ⟨hbPos, hb⟩]
  change ((-(1 / (p*(1-p)^3))) * (a-b) - ((1-p)^2)⁻¹) / (a-b)^2 +
    ((1-q)^2)⁻¹ / (b-a)^2 =
      (-1+3*p+2*q-(p+q)^2) / (p*(1-p)^3*(1-q)^2*(p+q)^2)
  rw [hDiff, hDiff']
  clear_value p q
  field_simp [hp.ne', hpOne.ne', hqOne.ne', hAdd.ne', (sub_pos.2 hqp).ne']
  ring

private def scaledDepth (r : ℝ) : ℝ := (1-√(1-r))/2

private def cutoff (z : ℝ) : ℝ := (1-4*z+√(1+8*z))/4

private def lead (a b t : ℝ) : ℝ :=
  (Lagrange.interpolate (insert t {a, b} : Finset ℝ) id kernel).coeff 2

private theorem scaledDepth_mem {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    scaledDepth r ∈ Ioc (0 : ℝ) (1/2) := by
  let s := √(1-r)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs₂ : s^2 = 1-r := Real.sq_sqrt (sub_nonneg.2 hr.2)
  have hsOne : s < 1 := by nlinarith [hr.1]
  change 0 < (1-s)/2 ∧ (1-s)/2 ≤ 1/2
  constructor <;> linarith

private theorem scaledDepth_strict {a b : ℝ} (hab : a < b) (hb : b ≤ 1) :
    scaledDepth a < scaledDepth b := by
  have hSq := Real.sq_sqrt (sub_nonneg.2 hb)
  have hSq' := Real.sq_sqrt (sub_nonneg.2 (hab.le.trans hb))
  have hRoot : √(1-b) < √(1-a) :=
    (sq_lt_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp
      (by linarith only [hSq, hSq', hab])
  unfold scaledDepth
  linarith

private theorem quadratic_negative_iff {y z : ℝ} (hy : 0 ≤ y) (hz : 0 < z) :
    y+2*z-2*(y+z)^2 < 0 ↔ cutoff z < y := by
  let u := √(1+8*z)
  let v := (1-4*z-u)/4
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu₂ : u^2 = 1+8*z := Real.sq_sqrt (by linarith)
  have huOne : 1 < u := by
    apply (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hu).mp
    linarith only [hu₂, hz]
  have hv : v < 0 := by dsimp [v]; linarith
  have hfactor : y+2*z-2*(y+z)^2 = -2*((y-cutoff z)*(y-v)) := by
    change y+2*z-2*(y+z)^2 = -2*((y-(1-4*z+u)/4)*(y-(1-4*z-u)/4))
    nlinarith only [hu₂]
  rw [hfactor]
  have hyv : 0 < y-v := by linarith
  constructor
  · intro h
    have hp : 0 < (y-cutoff z)*(y-v) := by linarith
    exact sub_pos.mp (pos_of_mul_pos_left hp hyv.le)
  · intro h
    have hp := mul_pos (sub_pos.mpr h) hyv
    linarith

private theorem fixed_middle {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) b) (hb : b ≤ 1) :
    ((∃! t, t ∈ Ioo (0 : ℝ) a ∧ lead a b t = 0) ↔ cutoff (scaledDepth b) < scaledDepth a) ∧
      ((∀ t ∈ Ioo (0 : ℝ) a, 0 < lead a b t) ↔ scaledDepth a ≤ cutoff (scaledDepth b)) := by
  have haOne := ha.2.trans_le hb
  have hbPos := ha.1.trans ha.2
  have hnot : a ∉ ({b} : Finset ℝ) := by simpa using ha.2.ne
  have hcard : (insert a ({b} : Finset ℝ)).card = 2 := by simp [hnot]
  have hTail : ∀ x ∈ ({b} : Finset ℝ), a < x ∧ x ≤ 1 := by simpa using ⟨ha.2, hb⟩
  have hClass := confluent_fixed_tail ({b} : Finset ℝ) ⟨ha.1, haOne⟩ hTail
    (by rw [hcard]; exact ⟨1, by norm_num⟩)
  dsimp only at hClass
  simp only [hcard, Finset.prod_singleton, Finset.sum_singleton, Finset.erase_singleton,
    Finset.prod_empty, mul_one] at hClass
  rw [collision_value ha hb] at hClass
  let p := √(1-a)
  let q := √(1-b)
  let y := scaledDepth a
  let z := scaledDepth b
  have hp : 0 < p := Real.sqrt_pos.2 (sub_pos.2 haOne)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hy := (scaledDepth_mem ⟨ha.1, haOne.le⟩).1
  have hz := (scaledDepth_mem ⟨hbPos, hb⟩).1
  have hpOne : 0 < 1-p := by change 0 < (1-p)/2 at hy; linarith
  have hqOne : 0 < 1-q := by change 0 < (1-q)/2 at hz; linarith
  have hden : 0 < p*(1-p)^3*(1-q)^2*(p+q)^2 := by positivity
  have hNum : -1+3*p+2*q-(p+q)^2 = 2*(y+2*z-2*(y+z)^2) := by
    change _ = 2*((1-p)/2+2*((1-q)/2)-2*((1-p)/2+(1-q)/2)^2)
    ring
  have hSign : (-1+3*p+2*q-(p+q)^2) / (p*(1-p)^3*(1-q)^2*(p+q)^2) < 0 ↔
      cutoff z < y := by
    rw [hNum]
    simp only [div_neg_iff, hden, not_lt_of_gt hden, and_false, and_true, false_or,
      mul_neg_iff, show (0 : ℝ) < 2 by norm_num, show ¬ ((2 : ℝ) < 0) by norm_num,
      true_and, false_and, or_false]
    exact quadratic_negative_iff hy.le hz
  have hUnique : (∃! t, t ∈ Ioo (0 : ℝ) a ∧ lead a b t = 0) ↔ cutoff z < y :=
    hClass.2.1.trans hSign
  refine ⟨hUnique, ⟨?_, ?_⟩⟩
  · intro hPositive
    apply le_of_not_gt
    intro hAbove
    obtain ⟨t, ⟨ht, hzero⟩, _⟩ := hUnique.mpr hAbove
    exact (hPositive t ht).ne' hzero
  · intro hBelow
    exact hClass.2.2 <| le_of_not_gt fun hNeg => not_lt_of_ge hBelow (hSign.mp hNeg)

private theorem cutoff_lt_last_iff {b : ℝ} (hb : b ∈ Ioc (0 : ℝ) 1) :
    cutoff (scaledDepth b) < scaledDepth b ↔ (15/16 : ℝ) < b := by
  let z := scaledDepth b
  let q := √(1-b)
  have hz : 0 < z := (scaledDepth_mem hb).1
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hq₂ : q^2 = 1-b := Real.sq_sqrt (sub_nonneg.2 hb.2)
  rw [← quadratic_negative_iff hz.le hz]
  rw [show z+2*z-2*(z+z)^2 = z*(3-8*z) by ring]
  simp only [mul_neg_iff, hz, not_lt_of_gt hz, true_and, false_and, or_false]
  change 3-8*((1-q)/2) < 0 ↔ (15/16 : ℝ) < b
  rw [show (3-8*((1-q)/2) < 0) ↔ q < 1/4 by constructor <;> intro h <;> linarith]
  rw [← sq_lt_sq₀ hq (by norm_num : (0 : ℝ) ≤ 1/4)]
  constructor <;> intro h <;> linarith only [hq₂, h]

private theorem intermediate_depth {z y b : ℝ} (hz : z = scaledDepth b)
    (hb : b ∈ Ioc (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) z) :
    ∃ a ∈ Ioo (0 : ℝ) b, scaledDepth a = y := by
  have hzHalf := (scaledDepth_mem hb).2
  rw [← hz] at hzHalf
  have hyHalf := hy.2.trans_le hzHalf
  have hB : b = 4*z*(1-z) := by
    rw [hz]
    have hq₂ := Real.sq_sqrt (sub_nonneg.2 hb.2)
    unfold scaledDepth
    nlinarith only [hq₂]
  let a := 4*y*(1-y)
  have ha : 0 < a := mul_pos (mul_pos (by norm_num) hy.1) (sub_pos.mpr (by linarith))
  have hsep : 0 < 1-z-y := by linarith
  have hab : a < b := by
    rw [hB]
    have hprod := mul_pos (sub_pos.mpr hy.2) hsep
    dsimp [a]
    nlinarith only [hprod]
  refine ⟨a, ⟨ha, hab⟩, ?_⟩
  unfold scaledDepth
  have heq : 1-a = (1-2*y)^2 := by dsimp [a]; ring
  rw [heq, Real.sqrt_sq (show 0 ≤ 1-2*y by linarith)]
  ring

/-- The last depth gives an exact middle-depth cutoff and the sharp existence
boundary for three positive sampling depths. -/
theorem fixed_last_depth_classification {b : ℝ} (hb : b ∈ Ioc (0 : ℝ) 1) :
    let D (a t : ℝ) := (Lagrange.interpolate (insert t {a, b} : Finset ℝ) id kernel).coeff 2
    let z := (1-√(1-b))/2
    let threshold := (1-4*z+√(1+8*z))/4
    (∀ {a : ℝ}, a ∈ Ioo (0 : ℝ) b →
      let y := (1-√(1-a))/2
      ((∃! t, t ∈ Ioo (0 : ℝ) a ∧ D a t = 0) ↔ threshold < y) ∧
        ((∀ t ∈ Ioo (0 : ℝ) a, 0 < D a t) ↔ y ≤ threshold)) ∧
      ((∃ a ∈ Ioo (0 : ℝ) b, ∃! t, t ∈ Ioo (0 : ℝ) a ∧ D a t = 0) ↔ (15/16 : ℝ) < b) := by
  change (∀ {a : ℝ}, a ∈ Ioo (0 : ℝ) b →
      ((∃! t, t ∈ Ioo (0 : ℝ) a ∧ lead a b t = 0) ↔ cutoff (scaledDepth b) < scaledDepth a) ∧
        ((∀ t ∈ Ioo (0 : ℝ) a, 0 < lead a b t) ↔ scaledDepth a ≤ cutoff (scaledDepth b))) ∧
      ((∃ a ∈ Ioo (0 : ℝ) b, ∃! t, t ∈ Ioo (0 : ℝ) a ∧ lead a b t = 0) ↔ (15/16 : ℝ) < b)
  refine ⟨fun ha => fixed_middle ha hb.2, ⟨?_, ?_⟩⟩
  · rintro ⟨a, ha, hExists⟩
    exact (cutoff_lt_last_iff hb).mp
      (((fixed_middle ha hb.2).1.mp hExists).trans (scaledDepth_strict ha.2 hb.2))
  · intro hLast
    let z := scaledDepth b
    have hcut : cutoff z < z := (cutoff_lt_last_iff hb).mpr hLast
    have hz : 0 < z := (scaledDepth_mem hb).1
    let y := (max 0 (cutoff z)+z)/2
    have hy : y ∈ Ioo (0 : ℝ) z := by
      change 0 < y ∧ y < z
      have hmax := max_lt_iff.mpr ⟨hz, hcut⟩
      constructor <;> dsimp [y] <;> linarith [le_max_left (0 : ℝ) (cutoff z)]
    have hcy : cutoff z < y := by dsimp [y]; linarith [le_max_right (0 : ℝ) (cutoff z)]
    obtain ⟨a, ha, haEq⟩ := intermediate_depth rfl hb hy
    exact ⟨a, ha, (fixed_middle ha hb.2).1.mpr (haEq ▸ hcy)⟩

end D5.S3.Analytic.ShiftedXiPoisson.NymanVariableTailThreshold
