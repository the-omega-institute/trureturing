/- GID: D5/S3/Observer/Hilbert/NymanAutocorrelationEnclosure
   generality: G
   mirror-B: D5/B/S3/Observer/Hilbert/NymanAutocorrelationEnclosure
   mirror-E: none(waiver:universal-hilbert-theorem)
   anchors: []
   utility: none
   digest: Reciprocal-integer autocorrelations have a bounded logarithmic approximation. -/

import D5.S3.Observer.Hilbert.NymanPowerPhase
import D5.S3.Arith.FactorialRatio.GridAntidiagonalTrafficBound
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! The split at the integer dilation separates a logarithmic factorial integral from a centered
sawtooth integral. Bounds on adjacent cells telescope before passing to the infinite tail. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Observer.Hilbert.NymanAutocorrelationEnclosure

open Set MeasureTheory Filter Real Stirling
open D5.S3.Arith.FactorialRatio.GridAntidiagonalTrafficBound
open D5.S3.Constants.InnerProducts.FractionalReciprocalInnerProduct
open D5.S3.Observer.Hilbert.NymanPowerPhase D5.S3.Observer.Hilbert.NymanPowerSymbol
open scoped BigOperators Interval Topology

/-- On a normalized cell, the centered sawtooth pairs with the endpoint increment
and a signed integral of the third derivative. -/
private theorem centered_cell_identity (f d₁ d₂ d₃ : ℝ → ℝ)
    (hd₁ : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f (d₁ x) x)
    (hd₂ : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt d₁ (d₂ x) x)
    (hd₃ : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt d₂ (d₃ x) x)
    (hc₃ : ContinuousOn d₃ (Icc 0 1)) :
    (∫ x : ℝ in 0..1, (x - 1/2) * f x) =
      (f 1 - f 0) / 12 - (∫ x : ℝ in 0..1, x^2 * (1-x)^2 * d₃ x) / 24 := by
  let P (x : ℝ) := (x^2 - x) / 2
  let Q (x : ℝ) := x^2 * (1-x)^2 / 24
  let Q' (x : ℝ) := x * (1-x) * (1-2*x) / 12
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hP (x : ℝ) : HasDerivAt P (x - 1/2) x := by
    convert (((hasDerivAt_id' x).pow 2).sub (hasDerivAt_id' x)).div_const 2 using 1
    simp
    ring
  have hQ (x : ℝ) : HasDerivAt Q (Q' x) x := by
    have hlinear : HasDerivAt (fun t : ℝ => 1-t) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
    convert (((hasDerivAt_id' x).pow 2).mul (hlinear.pow 2)).div_const 24 using 1
    simp [Q']
    ring
  have hQ' (x : ℝ) : HasDerivAt Q' (P x + 1/12) x := by
    have hlinear : HasDerivAt (fun t : ℝ => 1-t) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
    have hdouble : HasDerivAt (fun t : ℝ => 1-2*t) (-2) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).const_mul 2)
    convert (((hasDerivAt_id' x).mul hlinear).mul hdouble).div_const 12 using 1
    simp [P]
    ring
  have hc : ContinuousOn f (Icc 0 1) := fun x hx => (hd₁ x hx).continuousAt.continuousWithinAt
  have hc₁ : ContinuousOn d₁ (Icc 0 1) := fun x hx => (hd₂ x hx).continuousAt.continuousWithinAt
  have hc₂ : ContinuousOn d₂ (Icc 0 1) := fun x hx => (hd₃ x hx).continuousAt.continuousWithinAt
  have hi₁ : IntervalIntegrable d₁ volume 0 1 := hc₁.intervalIntegrable_of_Icc h01
  have hi₂ : IntervalIntegrable d₂ volume 0 1 := hc₂.intervalIntegrable_of_Icc h01
  have hi₃ : IntervalIntegrable d₃ volume 0 1 := hc₃.intervalIntegrable_of_Icc h01
  have hcontinuousP : Continuous P := by dsimp [P]; fun_prop
  have hcontinuousQ : Continuous Q := by dsimp [Q]; fun_prop
  have hcontinuousQ' : Continuous Q' := by dsimp [Q']; fun_prop
  have hp₀ : Continuous (fun x : ℝ => x - 1/2) := by fun_prop
  have h₁ := intervalIntegral.integral_deriv_mul_eq_sub
    (a := 0) (b := 1) (u := P) (u' := fun x : ℝ => x-1/2) (v := f) (v' := d₁)
    (fun x _ => hP x) (by simpa only [uIcc_of_le h01] using hd₁)
    (hp₀.intervalIntegrable _ _) hi₁
  rw [intervalIntegral.integral_add (f := fun x => (x - 1/2) * f x) (g := fun x => P x * d₁ x)
      (hp₀.continuousOn.mul hc |>.intervalIntegrable_of_Icc h01)
      (hcontinuousP.continuousOn.mul hc₁ |>.intervalIntegrable_of_Icc h01)] at h₁
  have h₂ := intervalIntegral.integral_deriv_mul_eq_sub
    (a := 0) (b := 1) (u := Q') (u' := fun x => P x + 1/12) (v := d₁) (v' := d₂)
    (fun x _ => hQ' x) (by simpa only [uIcc_of_le h01] using hd₂)
    ((hcontinuousP.add continuous_const).intervalIntegrable _ _) hi₂
  rw [intervalIntegral.integral_add (f := fun x => (P x + 1/12) * d₁ x)
    (g := fun x => Q' x * d₂ x)
    ((hcontinuousP.add continuous_const).continuousOn.mul hc₁ |>.intervalIntegrable_of_Icc h01)
    (hcontinuousQ'.continuousOn.mul hc₂ |>.intervalIntegrable_of_Icc h01)] at h₂
  simp_rw [add_mul] at h₂
  rw [intervalIntegral.integral_add (f := fun x => P x * d₁ x) (g := fun x => (1/12) * d₁ x)
    (hcontinuousP.continuousOn.mul hc₁ |>.intervalIntegrable_of_Icc h01) (hi₁.const_mul _),
    intervalIntegral.integral_const_mul] at h₂
  have h₃ := intervalIntegral.integral_deriv_mul_eq_sub
    (a := 0) (b := 1) (u := Q) (u' := Q') (v := d₂) (v' := d₃)
    (fun x _ => hQ x) (by simpa only [uIcc_of_le h01] using hd₃)
    (hcontinuousQ'.intervalIntegrable _ _) hi₃
  rw [intervalIntegral.integral_add (f := fun x => Q' x * d₂ x) (g := fun x => Q x * d₃ x)
      (hcontinuousQ'.continuousOn.mul hc₂ |>.intervalIntegrable_of_Icc h01)
      (hcontinuousQ.continuousOn.mul hc₃ |>.intervalIntegrable_of_Icc h01)] at h₃
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (f := f) (f' := d₁) (by simpa only [uIcc_of_le h01] using hd₁) hi₁
  have hP₀ : P 0 = 0 := by norm_num [P]
  have hP₁ : P 1 = 0 := by norm_num [P]
  have hQ₀ : Q 0 = 0 := by norm_num [Q]
  have hQ₁ : Q 1 = 0 := by norm_num [Q]
  have hQ'₀ : Q' 0 = 0 := by norm_num [Q']
  have hQ'₁ : Q' 1 = 0 := by norm_num [Q']
  simp only [hP₀, hP₁, zero_mul, sub_self] at h₁
  simp only [hQ'₀, hQ'₁, zero_mul, sub_self] at h₂
  simp only [hQ₀, hQ₁, zero_mul, sub_self] at h₃
  dsimp only [Q] at h₃
  rw [show (fun x => x ^ 2 * (1 - x) ^ 2 / 24 * d₃ x) =
      (fun x => (x ^ 2 * (1 - x) ^ 2 * d₃ x) / 24) by funext x; ring,
      intervalIntegral.integral_div] at h₃
  linarith only [h₁, h₂, h₃, hf]

private theorem centered_fractional_cell_correction (q n : ℕ) (hq : 0 < q)
    (w d₁ d₂ d₃ : ℝ → ℝ)
    (h₁ : ∀ x ∈ Icc ((n : ℝ) / q) ((q : ℝ)⁻¹ + n / q), HasDerivAt w (d₁ x) x)
    (h₂ : ∀ x ∈ Icc ((n : ℝ) / q) ((q : ℝ)⁻¹ + n / q), HasDerivAt d₁ (d₂ x) x)
    (h₃ : ∀ x ∈ Icc ((n : ℝ) / q) ((q : ℝ)⁻¹ + n / q), HasDerivAt d₂ (d₃ x) x)
    (hc : ContinuousOn d₃ (Icc ((n : ℝ) / q) ((q : ℝ)⁻¹ + n / q)))
    (hn : ∀ x ∈ Icc ((n : ℝ) / q) ((q : ℝ)⁻¹ + n / q), 0 ≤ d₃ x) :
    let a : ℝ := (n : ℝ) / q
    let b : ℝ := (q : ℝ)⁻¹ + a
    let err := (w b - w a) / (12 * q) -
      (∫ x in a..b, (Int.fract ((q : ℝ) * x) - 1/2) * w x)
    0 ≤ err ∧ err ≤ (d₂ b - d₂ a) / (384 * (q : ℝ)^3) := by
  let a : ℝ := (n : ℝ) / q
  let h : ℝ := (q : ℝ)⁻¹
  let g (x : ℝ) := h * x + a
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hh : 0 < h := inv_pos.mpr hqR
  have hg₀ : g 0 = a := by simp [g]
  have hg₁ : g 1 = h + a := by simp [g]
  have hg : MapsTo g (Icc 0 1) (Icc a (h + a)) := by
    intro x hx
    dsimp [g]
    exact ⟨by linarith [mul_nonneg hh.le hx.1],
      by linarith [mul_le_mul_of_nonneg_left hx.2 hh.le]⟩
  have hdg (x : ℝ) : HasDerivAt g h x := by
    simpa [g] using ((hasDerivAt_id' x).const_mul h).add_const a
  have hd₁ (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (w ∘ g) (h * d₁ (g x)) x := by
    convert (h₁ (g x) (hg hx)).comp x (hdg x) using 1
    ring
  have hd₂ (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun y => h * d₁ (g y)) (h^2 * d₂ (g x)) x := by
    convert ((h₂ (g x) (hg hx)).comp x (hdg x)).const_mul h using 1
    · rfl
    · ring
  have hd₃ (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun y => h^2 * d₂ (g y)) (h^3 * d₃ (g x)) x := by
    convert ((h₃ (g x) (hg hx)).comp x (hdg x)).const_mul (h^2) using 1
    · rfl
    · ring
  have hc' : ContinuousOn (fun x => h^3 * d₃ (g x)) (Icc 0 1) :=
    continuousOn_const.mul (hc.comp (by dsimp [g]; fun_prop) hg)
  have hi := centered_cell_identity (w ∘ g) _ _ _ hd₁ hd₂ hd₃ hc'
  have hthird : (∫ x : ℝ in 0..1, h^3 * d₃ (g x)) =
      h^2 * d₂ (g 1) - h^2 * d₂ (g 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (by simpa only [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hd₃)
      (hc'.intervalIntegrable_of_Icc zero_le_one)
  let weight (x : ℝ) := x^2 * (1-x)^2
  have hweight : Continuous weight := by dsimp [weight]; fun_prop
  have hnonneg (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ h^3 * d₃ (g x) :=
    mul_nonneg (pow_nonneg hh.le _) (hn (g x) (hg hx))
  have hlo : 0 ≤ ∫ x : ℝ in 0..1, weight x * (h^3 * d₃ (g x)) := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro x hx
    exact mul_nonneg (by dsimp [weight]; positivity) (hnonneg x hx)
  have hhi : (∫ x : ℝ in 0..1, weight x * (h^3 * d₃ (g x))) ≤
      (h^2 * d₂ (g 1) - h^2 * d₂ (g 0)) / 16 := by
    rw [← hthird, div_eq_mul_inv, mul_comm, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on zero_le_one
      ((hweight.continuousOn.mul hc').intervalIntegrable_of_Icc zero_le_one)
      ((hc'.const_mul _).intervalIntegrable_of_Icc zero_le_one)
    intro x hx
    apply mul_le_mul_of_nonneg_right _ (hnonneg x hx)
    have hl : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
    have hu : x * (1 - x) ≤ 1/4 := by nlinarith [sq_nonneg (x-1/2)]
    calc
      weight x = (x * (1 - x))^2 := by dsimp [weight]; ring
      _ ≤ (1/4 : ℝ)^2 := pow_le_pow_left₀ hl hu 2
      _ = _ := by norm_num
  let f (x : ℝ) := (Int.fract ((q : ℝ) * x) - 1/2) * w x
  have hsub := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1) f h a
  simp only [smul_eq_mul, mul_one, mul_zero, zero_add] at hsub
  change h * (∫ x in 0..1, f (g x)) = (∫ x in a..(h+a), f x) at hsub
  have hfract : (∫ x in 0..1, f (g x)) = ∫ x : ℝ in 0..1, (x-1/2) * (w ∘ g) x := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro x hx
    have hx' : (q : ℝ) * g x = (n : ℝ) + x := by
      dsimp [g, h, a]
      field_simp [hqR.ne']
      ring
    dsimp only [f, Function.comp_apply]
    rw [hx', Int.fract_natCast_add, Int.fract_eq_self.mpr ⟨hx.1.le, hx.2⟩]
  rw [hfract, hi] at hsub
  simp only [Function.comp_apply, hg₀, hg₁] at hsub
  change h * ((w (h+a) - w a) / 12 -
    (∫ x : ℝ in 0..1, weight x * (h^3 * d₃ (g x))) / 24) = _ at hsub
  rw [hg₀, hg₁] at hhi
  change 0 ≤ (w (h+a) - w a) / (12 * (q : ℝ)) - (∫ x in a..(h+a), f x) ∧
    (w (h+a) - w a) / (12 * (q : ℝ)) - (∫ x in a..(h+a), f x) ≤
      (d₂ (h+a) - d₂ a) / (384 * (q : ℝ)^3)
  rw [← hsub]
  have hscale (c : ℝ) : c / (12 * (q : ℝ)) = h * (c / 12) := by
    dsimp [h]
    field_simp
  have hscale' (c : ℝ) : c / (384 * (q : ℝ)^3) = h^3 * (c / 384) := by
    dsimp [h]
    field_simp
  rw [hscale, hscale']
  constructor
  · nlinarith only [mul_nonneg hh.le hlo]
  · nlinarith only [mul_le_mul_of_nonneg_left hhi hh.le]

private theorem cellIntegral_const (a b c : ℝ) :
    (∫ u in a..b, (u - 1 / 2) * c) =
      ((b^2 - a^2) / 2 - (b - a) / 2) * c := by
  have hx : IntervalIntegrable (fun u : ℝ => u) volume a b :=
    continuous_id.intervalIntegrable a b
  have hc : IntervalIntegrable (fun _ : ℝ => (1 / 2 : ℝ)) volume a b :=
    continuous_const.intervalIntegrable a b
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub hx hc, integral_id,
    intervalIntegral.integral_const]
  congr 1
  simp only [smul_eq_mul]
  ring

private theorem centered_cell_enclosure (w : ℝ → ℝ)
    (hc : ContinuousOn w (Icc 0 1)) (hm : MonotoneOn w (Icc 0 1)) :
    0 ≤ (∫ u : ℝ in 0..1, (u - 1 / 2) * w u) ∧
      (∫ u : ℝ in 0..1, (u - 1 / 2) * w u) ≤ (w 1 - w 0) / 8 := by
  let m : ℝ := 1 / 2
  have hm0 : 0 ≤ m := by norm_num [m]
  have hm1 : m ≤ 1 := by norm_num [m]
  have h0 : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  have hmid : m ∈ Icc 0 1 := ⟨hm0, hm1⟩
  have hcont : ContinuousOn (fun u => (u - m) * w u) (Icc 0 1) :=
    (continuous_id.sub continuous_const).continuousOn.mul hc
  have hleft : IntervalIntegrable (fun u => (u - m) * w u) volume 0 m :=
    (hcont.mono (Icc_subset_Icc_right hm1)).intervalIntegrable_of_Icc hm0
  have hright : IntervalIntegrable (fun u => (u - m) * w u) volume m 1 :=
    (hcont.mono (Icc_subset_Icc_left hm0)).intervalIntegrable_of_Icc hm1
  have hi (c a b : ℝ) : IntervalIntegrable (fun u => (u - m) * c) volume a b :=
    ((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable _ _
  have hll := intervalIntegral.integral_mono_on hm0 (hi (w m) 0 m) hleft
    (fun u hu => mul_le_mul_of_nonpos_left
      (hm ⟨hu.1, hu.2.trans hm1⟩ hmid hu.2) (sub_nonpos.mpr hu.2))
  have hlu := intervalIntegral.integral_mono_on hm0 hleft (hi (w 0) 0 m)
    (fun u hu => mul_le_mul_of_nonpos_left
      (hm h0 ⟨hu.1, hu.2.trans hm1⟩ hu.1) (sub_nonpos.mpr hu.2))
  have hrl := intervalIntegral.integral_mono_on hm1 (hi (w m) m 1) hright
    (fun u hu => mul_le_mul_of_nonneg_left
      (hm hmid ⟨hm0.trans hu.1, hu.2⟩ hu.1) (sub_nonneg.mpr hu.1))
  have hru := intervalIntegral.integral_mono_on hm1 hright (hi (w 1) m 1)
    (fun u hu => mul_le_mul_of_nonneg_left
      (hm ⟨hm0.trans hu.1, hu.2⟩ h1 hu.2) (sub_nonneg.mpr hu.1))
  have hl : -(w m) / 8 ≤ (∫ u in 0..m, (u - m) * w u) := by
    dsimp [m] at hll ⊢
    rw [cellIntegral_const] at hll
    linarith
  have hl' : (∫ u in 0..m, (u - m) * w u) ≤ -(w 0) / 8 := by
    dsimp [m] at hlu ⊢
    rw [cellIntegral_const] at hlu
    linarith
  have hr : w m / 8 ≤ (∫ u in m..1, (u - m) * w u) := by
    dsimp [m] at hrl ⊢
    rw [cellIntegral_const] at hrl
    linarith
  have hr' : (∫ u in m..1, (u - m) * w u) ≤ w 1 / 8 := by
    dsimp [m] at hru ⊢
    rw [cellIntegral_const] at hru
    linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hleft hright
  change 0 ≤ (∫ u in 0..1, (u - m) * w u) ∧
    (∫ u in 0..1, (u - m) * w u) ≤ (w 1 - w 0) / 8
  rw [← hsplit]
  constructor <;> linarith



private theorem centered_fractional_cell_enclosure (q n : ℕ) (hq : 0 < q) (w : ℝ → ℝ)
    (hc : ContinuousOn w (Icc ((n : ℝ) / q) ((q : ℝ)⁻¹ + n / q)))
    (hm : MonotoneOn w (Icc ((n : ℝ) / q) ((q : ℝ)⁻¹ + n / q))) :
    let a : ℝ := (n : ℝ) / q
    let d : ℝ := (q : ℝ)⁻¹
    let e := ∫ u in a..(d + a), (Int.fract ((q : ℝ) * u) - 1 / 2) * w u
    0 ≤ e ∧ e ≤ d * (w (d + a) - w a) / 8 := by
  let a : ℝ := (n : ℝ) / q
  let d : ℝ := (q : ℝ)⁻¹
  let f := fun t => (Int.fract ((q : ℝ) * t) - 1 / 2) * w t
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hd : 0 ≤ d := inv_nonneg.mpr hqR.le
  let g := fun u : ℝ => d * u + a
  have hg : MapsTo g (Icc 0 1) (Icc a (d + a)) := by
    intro u hu
    refine ⟨le_add_of_nonneg_left (mul_nonneg hd hu.1), ?_⟩
    simpa only [g, add_comm] using add_le_add_right (mul_le_of_le_one_right hd hu.2) a
  have cg : Continuous g := (continuous_const.mul continuous_id).add continuous_const
  have mg : Monotone g := by
    intro u v huv
    simpa only [g, add_comm] using add_le_add_right (mul_le_mul_of_nonneg_left huv hd) a
  have h := centered_cell_enclosure (w ∘ g) (hc.comp cg.continuousOn hg) (hm.comp (mg.monotoneOn _) hg)
  have heq : (∫ u in 0..1, f (g u)) = ∫ u in 0..1, (u - 1 / 2) * (w ∘ g) u := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro u hu
    have harg : (q : ℝ) * g u = (n : ℝ) + u := by
      dsimp only [g, d, a]
      field_simp [hqR.ne']
      ring
    dsimp only [f, Function.comp_apply]
    rw [harg, Int.fract_natCast_add, Int.fract_eq_self.mpr ⟨hu.1.le, hu.2⟩]
  have hsub := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1) f d a
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hsub
  change d * (∫ u in 0..1, f (g u)) = (∫ u in a..(d + a), f u) at hsub
  rw [heq] at hsub
  change 0 ≤ (∫ u in a..(d + a), f u) ∧
    (∫ u in a..(d + a), f u) ≤ d * (w (d + a) - w a) / 8
  rw [← hsub]
  have hbound := mul_le_mul_of_nonneg_left h.2 hd
  refine ⟨mul_nonneg hd h.1, ?_⟩
  simpa only [Function.comp_apply, g, mul_one, mul_zero, zero_add, mul_div_assoc] using hbound




private theorem centered_fractional_grid_enclosure (q n N : ℕ) (hq : 0 < q) (w : ℝ → ℝ)
    (hc : ContinuousOn w (Icc ((n : ℝ) / q) (((n + N : ℕ) : ℝ) / q)))
    (hm : MonotoneOn w (Icc ((n : ℝ) / q) (((n + N : ℕ) : ℝ) / q))) :
    let a : ℝ := (n : ℝ) / q
    let b : ℝ := ((n + N : ℕ) : ℝ) / q
    let e := ∫ u in a..b, (Int.fract ((q : ℝ) * u) - 1 / 2) * w u
    0 ≤ e ∧ e ≤ (w b - w a) / (8 * q) := by
  let a := fun k : ℕ => (((n + k : ℕ) : ℝ) / q)
  let d : ℝ := (q : ℝ)⁻¹
  let f := fun t => (Int.fract ((q : ℝ) * t) - 1 / 2) * w t
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have ha0 : a 0 = (n : ℝ) / q := by simp [a]
  have ha (k : ℕ) : d + a k = a (k + 1) := by
    simp only [d, a, Nat.cast_add, Nat.cast_one]
    field_simp [hqR.ne']
    ring
  have hmono : Monotone a := by
    intro i j hij
    dsimp only [a]
    gcongr
  have hsub (k : ℕ) (hk : k < N) :
      Icc (a k) (a (k + 1)) ⊆ Icc (a 0) (a N) :=
    Icc_subset_Icc (hmono (Nat.zero_le _)) (hmono (Nat.succ_le_of_lt hk))
  rw [← ha0] at hc hm
  have hint (k : ℕ) (hk : k < N) :
      IntervalIntegrable f volume (a k) (a (k + 1)) := by
    have hle := hmono (Nat.le_succ k)
    let h := fun t : ℝ => ((q : ℝ) * t - ((n + k : ℕ) : ℝ) - 1 / 2) * w t
    have hlin : Continuous (fun t : ℝ => (q : ℝ) * t - ((n + k : ℕ) : ℝ) - 1 / 2) :=
      ((continuous_const.mul continuous_id).sub continuous_const).sub continuous_const
    have hcont : ContinuousOn h (Icc (a k) (a (k + 1))) :=
      hlin.continuousOn.mul (hc.mono (hsub k hk))
    apply (hcont.intervalIntegrable_of_Icc hle).congr_uIoo
    intro t ht
    rw [uIoo_of_le hle] at ht
    have hu0 : ((n + k : ℕ) : ℝ) < (q : ℝ) * t := by
      have hlt := (div_lt_iff₀ hqR).mp ht.1
      simpa only [mul_comm] using hlt
    have hu1 : (q : ℝ) * t < ((n + k : ℕ) : ℝ) + 1 := by
      have hlt := (lt_div_iff₀ hqR).mp ht.2
      simpa only [Nat.add_assoc, Nat.cast_add, Nat.cast_succ, ← add_assoc, mul_comm] using hlt
    have hfract : Int.fract ((q : ℝ) * t) = (q : ℝ) * t - ((n + k : ℕ) : ℝ) := by
      conv_lhs =>
        rw [show (q : ℝ) * t = ((n + k : ℕ) : ℝ) + ((q : ℝ) * t - ((n + k : ℕ) : ℝ)) by ring,
          Int.fract_natCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    simp only [h, f, hfract]
  have hcell (k : ℕ) (hk : k < N) :
      0 ≤ (∫ u in a k..a (k + 1), f u) ∧
        (∫ u in a k..a (k + 1), f u) ≤ d * (w (a (k + 1)) - w (a k)) / 8 := by
    have hc' : ContinuousOn w (Icc (a k) (d + a k)) := by
      rw [ha]
      exact hc.mono (hsub k hk)
    have hm' : MonotoneOn w (Icc (a k) (d + a k)) := by
      rw [ha]
      exact hm.mono (hsub k hk)
    have h := centered_fractional_cell_enclosure q (n + k) hq w hc' hm'
    change 0 ≤ (∫ u in a k..(d + a k), f u) ∧
      (∫ u in a k..(d + a k), f u) ≤ d * (w (d + a k) - w (a k)) / 8 at h
    simpa only [ha] using h
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  have htel (v : ℕ → ℝ) (m : ℕ) :
      (∑ k ∈ Finset.range m, (v (k + 1) - v k)) = v m - v 0 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  change 0 ≤ (∫ u in ((n : ℝ) / q)..a N, f u) ∧
    (∫ u in ((n : ℝ) / q)..a N, f u) ≤
      (w (a N) - w ((n : ℝ) / q)) / (8 * q)
  rw [← ha0, ← hsum]
  refine ⟨Finset.sum_nonneg (fun k hk => (hcell k (Finset.mem_range.mp hk)).1), ?_⟩
  calc
    _ ≤ ∑ k ∈ Finset.range N, d * (w (a (k + 1)) - w (a k)) / 8 :=
      Finset.sum_le_sum (fun k hk => (hcell k (Finset.mem_range.mp hk)).2)
    _ = (d / 8) * (w (a N) - w (a 0)) := by
      simp_rw [show ∀ x : ℝ, d * x / 8 = d / 8 * x from fun x => by ring]
      rw [← Finset.mul_sum, htel (fun k => w (a k)) N]
    _ = _ := by
      dsimp only [d]
      field_simp [hqR.ne']



private theorem centered_fractional_unit_enclosure (q j : ℕ) (hq : 0 < q) (hj : 1 ≤ j) :
    let e : ℝ := ∫ u : ℝ in (j : ℝ)..((j : ℝ) + 1),
      (Int.fract ((q : ℝ) * u) - 1 / 2) * (Int.fract u / u ^ 2)
    0 ≤ e ∧ e ≤ (((j : ℝ) + 1) ^ 2)⁻¹ / (8 * (q : ℝ)) := by
  let w : ℝ → ℝ := fun t => (t - (j : ℝ)) / t ^ 2
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hc : ContinuousOn w (Icc (j : ℝ) ((j : ℝ) + 1)) :=
    (continuous_id.sub continuous_const).continuousOn.div (continuous_id.pow 2).continuousOn
      (fun x hx => pow_ne_zero 2 (ne_of_gt (zero_lt_one.trans_le (hjR.trans hx.1))))
  have hm : MonotoneOn w (Icc (j : ℝ) ((j : ℝ) + 1)) := by
    intro x hx y hy hxy
    have hx0 : 0 < x := zero_lt_one.trans_le (hjR.trans hx.1)
    have hy0 : 0 < y := zero_lt_one.trans_le (hjR.trans hy.1)
    have hxx : 0 ≤ 2 * (j : ℝ) - x := by linarith [hx.2]
    have hyy : 0 ≤ 2 * (j : ℝ) - y := by linarith [hy.2]
    have hfactor : 0 ≤ (j : ℝ) * (x + y) - x * y := by
      nlinarith [mul_nonneg hx0.le hyy, mul_nonneg hy0.le hxx]
    apply (div_le_div_iff₀ (sq_pos_of_pos hx0) (sq_pos_of_pos hy0)).2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) hfactor]
  have hleft : ((j * q : ℕ) : ℝ) / q = (j : ℝ) := by
    rw [Nat.cast_mul, mul_div_cancel_right₀ _ hqR.ne']
  have hright : (((j * q + q : ℕ) : ℝ) / q) = (j : ℝ) + 1 := by
    rw [Nat.cast_add, add_div, hleft, div_self hqR.ne']
  have hb := centered_fractional_grid_enclosure q (j * q) q hq w
    (by rwa [hleft, hright]) (by rwa [hleft, hright])
  dsimp only at hb
  rw [hleft, hright] at hb
  have heq : (∫ u : ℝ in (j : ℝ)..((j : ℝ) + 1),
      (Int.fract ((q : ℝ) * u) - 1 / 2) * w u) =
    ∫ u : ℝ in (j : ℝ)..((j : ℝ) + 1),
      (Int.fract ((q : ℝ) * u) - 1 / 2) * (Int.fract u / u ^ 2) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
    intro u hu
    have hfract : Int.fract u = u - (j : ℝ) := by
      conv_lhs =>
        rw [show u = (j : ℝ) + (u - (j : ℝ)) by ring, Int.fract_natCast_add,
          Int.fract_eq_self.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩]
    simp only [w, hfract]
  rw [heq] at hb
  have hzero : w j = 0 := by simp [w]
  have hone : w ((j : ℝ) + 1) = (((j : ℝ) + 1) ^ 2)⁻¹ := by
    dsimp only [w]
    rw [show (j : ℝ) + 1 - j = 1 by ring, one_div]
  simpa only [hzero, hone, sub_zero] using hb




private theorem centered_fractional_tail_integrable (q : ℕ) :
    IntegrableOn (fun u : ℝ =>
      (Int.fract ((q : ℝ) * u) - 1/2) * (Int.fract u / u^2)) (Ioi (1 : ℝ)) := by
  let f := fun u : ℝ => (Int.fract ((q : ℝ) * u) - 1/2) * (Int.fract u / u^2)
  have hf : Measurable f := by
    dsimp only [f]
    fun_prop
  change IntegrableOn f (Ioi (1 : ℝ))
  refine tailIntegrand_integrableOn_Ioi_one.mono' hf.aestronglyMeasurable ?_
  filter_upwards with u
  change |(Int.fract ((q : ℝ) * u) - 1 / 2) * (Int.fract u / u ^ 2)| ≤
    Int.fract u / u ^ 2
  have hweight := div_nonneg (Int.fract_nonneg u) (sq_nonneg u)
  rw [abs_mul, abs_of_nonneg hweight]
  have habs : |Int.fract ((q : ℝ) * u) - 1 / 2| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith [Int.fract_nonneg ((q : ℝ) * u)],
      by linarith [Int.fract_lt_one ((q : ℝ) * u)]⟩
  exact mul_le_of_le_one_left hweight habs

private theorem centered_fractional_unit_correction (q j : ℕ) (hq : 0 < q) (hj : 1 ≤ j) :
    let err := ((j : ℝ) + 1)⁻¹ ^ 2 / (12 * q) -
      (∫ t : ℝ in (j : ℝ)..((j : ℝ) + 1),
        (Int.fract ((q : ℝ) * t) - 1/2) * (Int.fract t / t^2))
    0 ≤ err ∧ err ≤ 1 / (96 * (q : ℝ)^3 * (j : ℝ)^3) := by
  let w (t : ℝ) := (t - (j : ℝ)) / t^2
  let d₁ (t : ℝ) := (2 * (j : ℝ) - t) / t^3
  let d₂ (t : ℝ) := (2*t - 6*(j : ℝ)) / t^4
  let d₃ (t : ℝ) := (24*(j : ℝ) - 6*t) / t^5
  let f (t : ℝ) := (Int.fract ((q : ℝ) * t) - 1/2) * w t
  let g (t : ℝ) := (Int.fract ((q : ℝ) * t) - 1/2) * (Int.fract t / t^2)
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj₀ : (0 : ℝ) < j := zero_lt_one.trans_le hjR
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have h₁ (t : ℝ) (ht : 0 < t) : HasDerivAt w (d₁ t) t := by
    convert ((hasDerivAt_id' t).sub_const (j : ℝ)).div
      ((hasDerivAt_id' t).pow 2) (pow_ne_zero 2 ht.ne') using 1
    dsimp [d₁]
    field_simp
    ring
  have h₂ (t : ℝ) (ht : 0 < t) : HasDerivAt d₁ (d₂ t) t := by
    convert ((hasDerivAt_const t (2 * (j : ℝ))).fun_sub (hasDerivAt_id' t)).div
      ((hasDerivAt_id' t).pow 3) (pow_ne_zero 3 ht.ne') using 1
    dsimp [d₂]
    field_simp
    ring
  have h₃ (t : ℝ) (ht : 0 < t) : HasDerivAt d₂ (d₃ t) t := by
    convert (((hasDerivAt_id' t).const_mul 2).sub_const (6 * (j : ℝ))).div
      ((hasDerivAt_id' t).pow 4) (pow_ne_zero 4 ht.ne') using 1
    dsimp [d₃]
    field_simp
    ring
  have hc : ContinuousOn d₃ (Icc (j : ℝ) ((j : ℝ) + 1)) :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).continuousOn).div
      (continuous_id.pow 5).continuousOn fun _ ht => pow_ne_zero 5 (hj₀.trans_le ht.1).ne'
  have hn (t : ℝ) (ht : t ∈ Icc (j : ℝ) ((j : ℝ) + 1)) : 0 ≤ d₃ t := by
    apply div_nonneg _ (pow_nonneg (hj₀.le.trans ht.1) _)
    linarith [ht.2]
  have ha : (j : ℝ) ≤ j + 1 := by linarith
  have hfg : EqOn f g (Ioo (j : ℝ) ((j : ℝ) + 1)) := by
    intro t ht
    have hfract : Int.fract t = t - j := by
      conv_lhs =>
        rw [show t = (j : ℝ) + (t - (j : ℝ)) by ring, Int.fract_natCast_add,
          Int.fract_eq_self.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    simp only [f, g, w, hfract]
  have hintg : IntervalIntegrable g volume (j : ℝ) ((j : ℝ) + 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mpr
      ((centered_fractional_tail_integrable q).mono_set fun _ ht => hjR.trans_lt ht.1)
  have hintf : IntervalIntegrable f volume (j : ℝ) ((j : ℝ) + 1) := by
    refine hintg.congr_uIoo ?_
    simpa only [uIoo_of_le ha] using hfg.symm
  let a (k : ℕ) : ℝ := (((j * q + k : ℕ) : ℝ) / q)
  have ha₀ : a 0 = j := by simp [a, hqR.ne']
  have haend : a q = (j : ℝ) + 1 := by simp [a, add_div, hqR.ne']
  have hastep (k : ℕ) : (q : ℝ)⁻¹ + a k = a (k + 1) := by
    dsimp [a]
    push_cast
    field_simp
    ring
  have hmono : Monotone a := by
    intro k l hkl
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left hkl _) hqR.le
  have hsub (k : ℕ) (hk : k < q) :
      Icc (a k) (a (k+1)) ⊆ Icc (j : ℝ) ((j : ℝ) + 1) := by
    simpa only [ha₀, haend] using
      (Icc_subset_Icc (hmono (Nat.zero_le k)) (hmono (Nat.succ_le_of_lt hk)))
  have hcell (k : ℕ) (hk : k < q) :
      let err := (w (a (k+1)) - w (a k)) / (12 * q) -
        (∫ t in a k..a (k+1), f t)
      0 ≤ err ∧ err ≤ (d₂ (a (k+1)) - d₂ (a k)) / (384 * (q : ℝ)^3) := by
    have hsub' : Icc (a k) ((q : ℝ)⁻¹ + a k) ⊆ Icc (j : ℝ) ((j : ℝ) + 1) := by
      rw [hastep]
      exact hsub k hk
    have hb := centered_fractional_cell_correction q (j * q + k) hq w d₁ d₂ d₃
      (fun t ht => h₁ t (hj₀.trans_le (hsub' ht).1))
      (fun t ht => h₂ t (hj₀.trans_le (hsub' ht).1))
      (fun t ht => h₃ t (hj₀.trans_le (hsub' ht).1)) (hc.mono hsub')
      (fun t ht => hn t (hsub' ht))
    change 0 ≤ (w ((q : ℝ)⁻¹ + a k) - w (a k)) / (12 * q) -
      (∫ t in a k..((q : ℝ)⁻¹ + a k), f t) ∧
      (w ((q : ℝ)⁻¹ + a k) - w (a k)) / (12 * q) -
        (∫ t in a k..((q : ℝ)⁻¹ + a k), f t) ≤
        (d₂ ((q : ℝ)⁻¹ + a k) - d₂ (a k)) / (384 * (q : ℝ)^3) at hb
    rw [hastep k] at hb
    exact hb
  have hcellInt (k : ℕ) (hk : k < q) : IntervalIntegrable f volume (a k) (a (k+1)) :=
    hintf.mono_set (by simpa only [uIcc_of_le ha, uIcc_of_le (hmono k.le_succ)] using hsub k hk)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := q) hcellInt
  have hsum₀ := Finset.sum_nonneg (s := Finset.range q)
    (fun k hk => (hcell k (Finset.mem_range.mp hk)).1)
  have hsum₁ := Finset.sum_le_sum (s := Finset.range q)
    (fun k hk => (hcell k (Finset.mem_range.mp hk)).2)
  have htel (v : ℝ → ℝ) (m : ℕ) :
      (∑ k ∈ Finset.range m, (v (a (k+1)) - v (a k))) = v (a m) - v (a 0) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, htel, hsum, ha₀, haend] at hsum₀
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, htel, hsum, ← Finset.sum_div, htel,
    ha₀, haend] at hsum₁
  have hw : w ((j : ℝ) + 1) - w j = ((j : ℝ) + 1)⁻¹ ^ 2 := by
    dsimp [w]
    rw [show (j : ℝ) + 1 - j = 1 by ring, sub_self, zero_div, sub_zero, one_div, inv_pow]
  have hdend : d₂ ((j : ℝ) + 1) - d₂ j ≤ 4 / (j : ℝ)^3 := by
    have hright : d₂ ((j : ℝ) + 1) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      linarith
    have hleft : d₂ j = -(4 / (j : ℝ)^3) := by
      dsimp [d₂]
      field_simp
      ring
    linarith
  have heq : (∫ t in (j : ℝ)..((j : ℝ)+1), f t) = ∫ t in (j : ℝ)..((j : ℝ)+1), g t :=
    intervalIntegral.integral_congr_Ioo_of_le ha hfg
  rw [hw, heq] at hsum₀ hsum₁
  refine ⟨hsum₀, hsum₁.trans ?_⟩
  calc
    _ ≤ (4 / (j : ℝ)^3) / (384 * (q : ℝ)^3) := div_le_div_of_nonneg_right hdend (by positivity)
    _ = _ := by field_simp; ring

private theorem centered_fractional_tail_correction (q : ℕ) (hq : 0 < q) :
    let err := (π^2 / 6 - 1) / (12 * q) -
      (∫ u in Ioi (1 : ℝ), (Int.fract ((q : ℝ) * u) - 1/2) * (Int.fract u / u^2))
    0 ≤ err ∧ err ≤ 1 / (48 * (q : ℝ)^3) := by
  let f (t : ℝ) := (Int.fract ((q : ℝ) * t) - 1/2) * (Int.fract t / t^2)
  let x (k : ℕ) : ℝ := (k : ℝ) + 1
  let c (k : ℕ) : ℝ := (x k + 1)⁻¹ ^ 2 / (12 * q)
  let e (k : ℕ) : ℝ := c k - ∫ u in x k..x (k+1), f u
  let major (k : ℕ) : ℝ := 1 / (x k) - 1 / (x (k+1))
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hx (k : ℕ) : 1 ≤ x k := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hx' (k : ℕ) : 0 < x k := zero_lt_one.trans_le (hx k)
  have hxs (k : ℕ) : x (k+1) = x k + 1 := by push_cast [x]; ring
  have hinterval (k : ℕ) : IntervalIntegrable f volume (x k) (x (k+1)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by rw [hxs]; linarith)).mpr
    exact (centered_fractional_tail_integrable q).mono_set fun _ ht => (hx k).trans_lt ht.1
  have he (k : ℕ) : 0 ≤ e k ∧ e k ≤ 1 / (96 * (q : ℝ)^3 * (x k)^3) := by
    have h := centered_fractional_unit_correction q (k+1) hq (by omega)
    dsimp only at h
    push_cast at h
    simpa only [e, c, x, f, hxs] using h
  have hmajor (k : ℕ) : e k ≤ (1 / (48 * (q : ℝ)^3)) * major k := by
    refine (he k).2.trans ?_
    have hm : major k = 1 / ((x k) * (x k + 1)) := by
      dsimp [major]
      rw [hxs]
      field_simp [ne_of_gt (hx' k), show x k + 1 ≠ 0 by positivity]
      ring
    rw [hm, show (1 / (48 * (q : ℝ)^3)) * (1 / (x k * (x k + 1))) =
      1 / (48 * (q : ℝ)^3 * (x k * (x k + 1))) by field_simp]
    apply one_div_le_one_div_of_le (by positivity)
    have hx2 : x k + 1 ≤ 2 * (x k)^2 := by nlinarith [hx k, sq_nonneg (x k-1)]
    calc
      _ ≤ 48 * (q : ℝ)^3 * (x k * (2 * (x k)^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx2 (hx' k).le) (by positivity)
      _ = _ := by ring
  have hfinite (n : ℕ) :
      0 ≤ (∑ k ∈ Finset.range n, c k) - (∫ u in (1 : ℝ)..x n, f u) ∧
        (∑ k ∈ Finset.range n, c k) - (∫ u in (1 : ℝ)..x n, f u) ≤
          1 / (48 * (q : ℝ)^3) := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (n := n) (fun k _ => hinterval k)
    have hx0 : x 0 = 1 := by simp [x]
    rw [hx0] at hsum
    rw [← hsum, ← Finset.sum_sub_distrib]
    change 0 ≤ ∑ k ∈ Finset.range n, e k ∧
      (∑ k ∈ Finset.range n, e k) ≤ 1 / (48 * (q : ℝ)^3)
    refine ⟨Finset.sum_nonneg (fun k _ => (he k).1), ?_⟩
    calc
      _ ≤ ∑ k ∈ Finset.range n, (1 / (48 * (q : ℝ)^3)) * major k :=
        Finset.sum_le_sum (fun k _ => hmajor k)
      _ = (1 / (48 * (q : ℝ)^3)) * (1 - 1 / (x n)) := by
        rw [← Finset.mul_sum]
        simp only [major, Finset.sum_range_sub', hx0, div_one]
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (by linarith [one_div_nonneg.mpr (hx' n).le])
  have hxt : Tendsto x atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hi := intervalIntegral_tendsto_integral_Ioi (1 : ℝ)
    (centered_fractional_tail_integrable q) hxt
  have hz := (hasSum_nat_add_iff' (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)^2) 2).mpr hasSum_zeta_two
  have hζ : HasSum (fun k : ℕ => (x k + 1)⁻¹ ^ 2) (π^2 / 6 - 1) := by
    convert hz using 1
    · ext k
      simp only [x, Nat.cast_add, Nat.cast_ofNat, one_div, inv_pow]
      ring
    · norm_num [Finset.sum_range_succ]
  have hc := (hζ.div_const (12 * (q : ℝ))).tendsto_sum_nat
  have hlimit := hc.sub hi
  exact ⟨ge_of_tendsto' hlimit (fun n => (hfinite n).1),
    le_of_tendsto' hlimit (fun n => (hfinite n).2)⟩

private theorem centered_fractional_tail_enclosure (q : ℕ) (hq : 0 < q) :
    let e : ℝ := ∫ u in Ioi (1 : ℝ),
      (Int.fract ((q : ℝ) * u) - 1 / 2) * (Int.fract u / u ^ 2)
    0 ≤ e ∧ e ≤ 1 / (8 * (q : ℝ)) := by
  let f := fun u : ℝ => (Int.fract ((q : ℝ) * u) - 1 / 2) * (Int.fract u / u ^ 2)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hint : IntegrableOn f (Ioi (1 : ℝ)) := centered_fractional_tail_integrable q
  let x := fun k : ℕ => (k : ℝ) + 1
  have hx (k : ℕ) : 0 < x k := by
    dsimp only [x]
    positivity
  have hxp (k : ℕ) : x (k + 1) = x k + 1 := by
    dsimp only [x]
    push_cast
    ring
  have hxi (k : ℕ) : 1 ≤ x k := by
    dsimp only [x]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hinterval (k : ℕ) : IntervalIntegrable f volume (x k) (x (k + 1)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by rw [hxp]; linarith)).mpr
    exact hint.mono_set (fun u hu => (hxi k).trans_lt hu.1)
  have hunit (k : ℕ) :
      0 ≤ (∫ u in x k..x (k + 1), f u) ∧
        (∫ u in x k..x (k + 1), f u) ≤ ((x k)⁻¹ - (x (k + 1))⁻¹) / (8 * (q : ℝ)) := by
    have hc := centered_fractional_unit_enclosure q (k + 1) hq (by omega)
    dsimp only at hc
    rw [show ((k + 1 : ℕ) : ℝ) = x k by simp [x], ← hxp k] at hc
    refine ⟨hc.1, hc.2.trans ?_⟩
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [hxp]
    calc
      _ ≤ (x k * (x k + 1))⁻¹ := by
        rw [← one_div, ← one_div]
        apply one_div_le_one_div_of_le (mul_pos (hx k) (by positivity))
        nlinarith [hx k]
      _ = _ := by
        field_simp [ne_of_gt (hx k), show x k + 1 ≠ 0 by positivity]
        ring
  have hfinite (n : ℕ) :
      0 ≤ (∫ u in (1 : ℝ)..x n, f u) ∧ (∫ u in (1 : ℝ)..x n, f u) ≤ 1 / (8 * (q : ℝ)) := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := n) (fun k _ => hinterval k)
    have hx0 : x 0 = 1 := by simp [x]
    rw [hx0] at hsum
    rw [← hsum]
    refine ⟨Finset.sum_nonneg (fun k _ => (hunit k).1), ?_⟩
    calc
      _ ≤ ∑ k ∈ Finset.range n, ((x k)⁻¹ - (x (k + 1))⁻¹) / (8 * (q : ℝ)) :=
        Finset.sum_le_sum (fun k _ => (hunit k).2)
      _ = (1 - (x n)⁻¹) / (8 * (q : ℝ)) := by
        rw [← Finset.sum_div, Finset.sum_range_sub' (fun k => (x k)⁻¹)]
        simp [x]
      _ ≤ _ := div_le_div_of_nonneg_right (sub_le_self _ (inv_nonneg.mpr (hx n).le)) (by positivity)
  have hxt : Tendsto x atTop atTop := by
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hlimit := intervalIntegral_tendsto_integral_Ioi (1 : ℝ) hint hxt
  exact ⟨ge_of_tendsto' hlimit (fun n => (hfinite n).1),
    le_of_tendsto' hlimit (fun n => (hfinite n).2)⟩



theorem integrable_fract_div (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => Int.fract t / t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc a b) :=
    (continuous_const.intervalIntegrable a b).1
  have hm : Measurable (fun t : ℝ => Int.fract t / t) := by fun_prop
  refine h1.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht0 : 0 < t := ha.trans_lt ht.1
  have hfloor : (0 : ℝ) ≤ (⌊t⌋ : ℤ) := by exact_mod_cast (Int.floor_nonneg.mpr ht0.le)
  rw [Real.norm_of_nonneg (div_nonneg (Int.fract_nonneg _) ht0.le), div_le_one ht0]
  exact sub_le_self _ hfloor

private theorem integral_fract_div_first :
    (∫ t in (0 : ℝ)..1, Int.fract t / t) = 1 := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rw [setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (1 : ℝ)) ?_]
  · simp
  · intro t ht
    dsimp only
    rw [Int.fract_eq_self.mpr ⟨ht.1.le, ht.2⟩, div_self ht.1.ne']

private theorem integral_fract_div_unit (n : ℕ) (hn : 1 ≤ n) :
    (∫ t in (n : ℝ)..(n + 1 : ℝ), Int.fract t / t) =
      1 - n * (Real.log ((n : ℝ) + 1) - Real.log n) := by
  have h0 : 0 < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hn)
  have hends : (n : ℝ) ≤ n + 1 := by linarith
  have heq : (∫ t in (n : ℝ)..(n + 1 : ℝ), Int.fract t / t) =
      ∫ t in (n : ℝ)..(n + 1 : ℝ), (1 : ℝ) - n * t⁻¹ := by
    rw [intervalIntegral.integral_of_le hends, intervalIntegral.integral_of_le hends,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have ht0 := h0.trans ht.1
    have hf : Int.fract t = t - n := by
      rw [← Int.fract_sub_natCast, Int.fract_eq_self]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    dsimp only
    rw [hf]
    field_simp
  have hInv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume (n : ℝ) (n+1 : ℝ) := by
    refine ContinuousOn.intervalIntegrable_of_Icc hends ?_
    exact continuousOn_id.inv₀ fun t ht => (h0.trans_le ht.1).ne'
  rw [heq, intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (hInv.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_inv_of_pos h0 (by linarith), Real.log_div (by positivity) h0.ne']
  simp [smul_eq_mul]

theorem integral_fract_div_log_factorial (n : ℕ) (hn : 1 ≤ n) :
    (∫ t in (0 : ℝ)..(n : ℝ), Int.fract t / t) =
      (n : ℝ) - n * Real.log n + Real.log ((n.factorial : ℕ) : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simpa using integral_fract_div_first
  | succ n hn ih =>
    have h0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hstep : (n : ℝ) ≤ n + 1 := by linarith
    rw [Nat.cast_succ, ← intervalIntegral.integral_add_adjacent_intervals
      (integrable_fract_div 0 n le_rfl h0) (integrable_fract_div n (n+1) h0 hstep),
      ih, integral_fract_div_unit n hn, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      Real.log_mul (by positivity) (by exact_mod_cast Nat.factorial_ne_zero n)]
    ring

private theorem autocorrelation_split (q : ℕ) (hq : 0 < q) :
    (q : ℝ) * autocorrelation (q : ℝ)⁻¹ =
      (∫ t in 0..(q : ℝ), Int.fract t / t) +
        (∫ v in Ioi (1 : ℝ), Int.fract ((q : ℝ) * v) * (Int.fract v / v ^ 2)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hi := density_integrable q
  have hsplit :
      (∫ t in Ioi (0 : ℝ), density q t) =
      (∫ t in Ioc (0 : ℝ) (q : ℝ), density q t) +
        (∫ t in Ioi (q : ℝ), density q t) := by
    rw [← Ioc_union_Ioi_eq_Ioi hqR.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hqR.le))]
  have hfront :
      (∫ t in Ioc (0 : ℝ) (q : ℝ), density q t) =
      (q : ℝ)⁻¹ * (∫ t in 0..(q : ℝ), Int.fract t / t) := by
    rw [← intervalIntegral.integral_of_le hqR.le, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_Ioo_of_le hqR.le
      (fun t ht => density_reciprocal q ht.1 ht.2)
  have hsub := integral_comp_mul_left_Ioi' (density q) 1 hqR
  simp only [smul_eq_mul, mul_one] at hsub
  have htail :
      (q : ℝ) * (∫ t in Ioi (q : ℝ), density q t) =
        ∫ v in Ioi (1 : ℝ), Int.fract ((q : ℝ) * v) * (Int.fract v / v ^ 2) := by
    rw [← hsub, ← mul_assoc, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro v hv
    have hv0 : (0 : ℝ) < v := zero_lt_one.trans hv
    simp only [density, inv_mul_cancel_left₀ hqR.ne']
    field_simp [hqR.ne', hv0.ne']
  change (q : ℝ) * (∫ t in Ioi (0 : ℝ), density q t) = _
  rw [hsplit, mul_add, htail, hfront, ← mul_assoc, mul_inv_cancel₀ hqR.ne', one_mul]

private theorem autocorrelation_tail_decomposition (q : ℕ) :
    (∫ v in Ioi (1 : ℝ), Int.fract ((q : ℝ) * v) * (Int.fract v / v ^ 2)) =
      (1 - eulerMascheroniConstant) / 2 +
        (∫ v in Ioi (1 : ℝ), (Int.fract ((q : ℝ) * v) - 1 / 2) *
          (Int.fract v / v ^ 2)) := by
  let g := fun v : ℝ => Int.fract v / v ^ 2
  have hg : IntegrableOn g (Ioi (1 : ℝ)) := tailIntegrand_integrableOn_Ioi_one
  have hf : IntegrableOn (fun v : ℝ => Int.fract ((q : ℝ) * v) * g v) (Ioi (1 : ℝ)) := by
    have hm : Measurable (fun v : ℝ => Int.fract ((q : ℝ) * v) * g v) := by
      dsimp only [g]
      fun_prop
    refine hg.mono' hm.aestronglyMeasurable ?_
    filter_upwards with v
    have hgv : 0 ≤ g v := div_nonneg (Int.fract_nonneg _) (sq_nonneg _)
    rw [Real.norm_of_nonneg (mul_nonneg (Int.fract_nonneg _) hgv)]
    exact mul_le_of_le_one_left hgv (Int.fract_lt_one _).le
  change (∫ v in Ioi (1 : ℝ), Int.fract ((q : ℝ) * v) * g v) =
    (1 - eulerMascheroniConstant) / 2 +
      (∫ v in Ioi (1 : ℝ), (Int.fract ((q : ℝ) * v) - 1 / 2) * g v)
  simp_rw [sub_mul]
  rw [integral_sub hf (hg.const_mul (1 / 2)), integral_const_mul]
  change _ = (1 - eulerMascheroniConstant) / 2 + (_ - (1 / 2) * ∫ v in Ioi (1 : ℝ), Int.fract v / v ^ 2)
  rw [show (∫ v in Ioi (1 : ℝ), Int.fract v / v ^ 2) = 1 - eulerMascheroniConstant from
    tail_integral_eq_one_sub_euler]
  ring

private theorem stirling_third_order_enclosure (q : ℕ) (hq : 0 < q) :
    let err := 1 / (12 * (q : ℝ)) - (log (stirlingSeq q) - log (sqrt π))
    0 ≤ err ∧ err ≤ 1 / (48 * (q : ℝ)^3) := by
  let u (n : ℕ) : ℝ := 1 / (12 * (n : ℝ)) - (log (stirlingSeq n) - log (sqrt π))
  have hstep (n : ℕ) (hn : 0 < n) :
      0 ≤ u n - u (n+1) ∧
        u n - u (n+1) ≤ 1 / (48 * (n : ℝ)^2 * ((n : ℝ)+1)^2) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    let x : ℝ := (m : ℝ) + 1
    have hx : 0 < x := by dsimp [x]; positivity
    have hrec : (1 : ℝ) / (12*x) - 1/(12*(x+1)) = 1/(12*x*(x+1)) := by
      field_simp [hx.ne', show x+1 ≠ 0 by positivity]
      ring
    have hupper := log_stirlingSeq_sdiff_le (m+1)
    have hlower := sum_le_hasSum ({0} : Finset ℕ) (fun k _ => by positivity)
      (log_stirlingSeq_sdiff_hasSum m)
    simp only [Finset.sum_singleton, zero_add, Nat.cast_one, pow_one] at hlower
    change 1 / (2 * (1 : ℝ) + 1) * (1 / (2 * ((m+1 : ℕ) : ℝ) + 1))^2 ≤ _ at hlower
    have hcast : ((m+1 : ℕ) : ℝ) = x := by simp [x]
    rw [hcast] at hupper hlower
    have hlow : 1 / (3*(2*x+1)^2) ≤
        log (stirlingSeq (m+1)) - log (stirlingSeq (m+2)) := by
      convert hlower using 1
      field_simp [show 2*x+1 ≠ 0 by positivity]
      ring
    have hdiff : 1/(12*x*(x+1)) - 1/(3*(2*x+1)^2) =
        1/(12*x*(x+1)*(2*x+1)^2) := by
      field_simp [hx.ne', show x+1 ≠ 0 by positivity, show 2*x+1 ≠ 0 by positivity]
      ring
    have hbound : 1/(12*x*(x+1)*(2*x+1)^2) ≤ 1/(48*x^2*(x+1)^2) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith only [mul_nonneg (show 0 ≤ 12*x*(x+1) by positivity)
        (show (0 : ℝ) ≤ (2*x+1)^2 - 4*x*(x+1) by ring_nf; norm_num)]
    simp only [Nat.cast_succ]
    change 0 ≤ u (m+1) - u ((m+1)+1) ∧
        u (m+1) - u ((m+1)+1) ≤ 1/(48*x^2*(x+1)^2)
    have hid : u (m+1) - u ((m+1)+1) = 1/(12*x*(x+1)) -
        (log (stirlingSeq (m+1)) - log (stirlingSeq (m+2))) := by
      unfold u
      simp only [Nat.cast_add, Nat.cast_one]
      change 1/(12*x) - _ - (1/(12*(x+1)) - _) = _
      linarith only [hrec]
    rw [hid]
    constructor
    · exact sub_nonneg.mpr (by simpa [x] using hupper)
    · exact ((sub_le_sub_left hlow _).trans_eq hdiff).trans hbound
  have hlim0 : Tendsto (fun n : ℕ => 1/(12*(n : ℝ))) atTop (𝓝 0) := by
    simpa only [div_div, mul_comm] using (tendsto_const_div_atTop_nhds_zero_nat (1/12 : ℝ))
  have hlogs := (continuousAt_log (by positivity : sqrt π ≠ 0)).tendsto.comp
    tendsto_stirlingSeq_sqrt_pi
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa [u] using hlim0.sub (hlogs.sub_const (log (sqrt π)))
  let v (k : ℕ) := u (k+q)
  have hv : Tendsto v atTop (𝓝 0) := hu.comp (tendsto_add_atTop_nat q)
  have hva : Antitone v := by
    apply antitone_nat_of_succ_le
    intro k
    have h := (hstep (k+q) (by omega)).1
    simpa only [v, Nat.add_right_comm] using sub_nonneg.mp h
  have hlow := hva.le_of_tendsto hv 0
  let C : ℝ := 1/(48*(q : ℝ)^2)
  let w (k : ℕ) := v k - C / ((k+q : ℕ) : ℝ)
  have hw : Monotone w := by
    apply monotone_nat_of_le_succ
    intro k
    let n : ℕ := k+q
    let x : ℝ := n
    have hqn : (q : ℝ) ≤ x := by dsimp [x, n]; exact_mod_cast (by omega : q ≤ k+q)
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have hx : 0 < x := hqR.trans_le hqn
    have hs := (hstep n (by dsimp [n]; omega)).2
    have hc : 1/(48*x^2*(x+1)^2) ≤ C/(x*(x+1)) := by
      rw [show C/(x*(x+1)) = 1/(48*(q : ℝ)^2*(x*(x+1))) by dsimp [C]; exact div_div _ _ _]
      apply one_div_le_one_div_of_le (by positivity)
      have hg : (q : ℝ)^2 ≤ x*(x+1) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hqn) (show 0 ≤ x+(q : ℝ) by positivity)]
      calc
        _ ≤ 48*(x*(x+1))*(x*(x+1)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by norm_num)) (by positivity)
        _ = _ := by ring
    have hr : C/x - C/(x+1) = C/(x*(x+1)) := by
      field_simp [hx.ne', show x+1 ≠ 0 by positivity]
      ring
    have hcast : ((k+1+q : ℕ) : ℝ) = x+1 := by dsimp [x,n]; push_cast; ring
    dsimp [w, v]
    rw [hcast, show k+1+q = n+1 by dsimp [n]; omega]
    linarith only [hs.trans hc, hr]
  have hC : Tendsto (fun k : ℕ => C / ((k+q : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat q)
  have hwlim : Tendsto w atTop (𝓝 0) := by simpa [w] using hv.sub hC
  have hup := hw.ge_of_tendsto hwlim 0
  simp only [v, zero_add] at hlow
  simp only [w, v, zero_add, sub_nonpos] at hup
  refine ⟨hlow, hup.trans_eq ?_⟩
  dsimp [C]
  rw [div_div]
  congr 1
  ring

private theorem autocorrelation_stirling_front (q : ℕ) (hq : 1 ≤ q) :
    log (stirlingSeq q) - log (sqrt π) =
      (∫ t in 0..(q : ℝ), Int.fract t / t) - (log (2 * π) + log q) / 2 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [log_stirlingSeq_formula, Real.log_div hqR.ne' (by positivity), log_exp,
    Real.log_sqrt Real.pi_nonneg, integral_fract_div_log_factorial q hq,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hqR.ne',
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) Real.pi_pos.ne']
  ring

/-- The scaled autocorrelation at a reciprocal integer exceeds its logarithmic main term by
at most the sum of the Stirling and centered tail bounds. -/
theorem autocorrelation_integer_enclosure (q : ℕ) (hq : 1 ≤ q) :
    let C := (1 - Real.eulerMascheroniConstant + Real.log (2 * Real.pi) + Real.log q) / 2
    (q : ℝ) * autocorrelation (q : ℝ)⁻¹ - C ∈ Icc 0 (5 / (24 * (q : ℝ))) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have htail := centered_fractional_tail_enclosure q hq
  have hst := log_factorial_upper_bound q hq
  have hfront := integral_fract_div_log_factorial q hq
  have hstlo : log (sqrt π) ≤ log (stirlingSeq q) :=
    Real.log_le_log (by positivity) (sqrt_pi_le_stirlingSeq (by omega))
  have hlog := autocorrelation_stirling_front q hq
  dsimp only
  rw [Set.mem_Icc, autocorrelation_split q hq, autocorrelation_tail_decomposition q]
  dsimp only at htail
  constructor
  · linarith only [htail.1, hstlo, hlog]
  · have hrat : (1 : ℝ) / (12 * q) + 1 / (8 * q) = 5 / (24 * q) := by
      field_simp [hqR.ne']
      ring
    linarith only [htail.2, hst, hfront, hrat]


/-- At reciprocal integers the first correction to the logarithmic approximation is
`π² / (72q)`. The deficit from this correction is nonnegative and of cubic order. -/
theorem autocorrelation_integer_correction (q : ℕ) (hq : 1 ≤ q) :
    let C := (1 - eulerMascheroniConstant + log (2 * π) + log q) / 2
    π^2 / (72 * (q : ℝ)) - ((q : ℝ) * autocorrelation (q : ℝ)⁻¹ - C) ∈
      Icc 0 (1 / (24 * (q : ℝ)^3)) := by
  have hp : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hp
  have htail := centered_fractional_tail_correction q hp
  have hst := stirling_third_order_enclosure q hp
  have hfront := autocorrelation_stirling_front q hq
  dsimp only at htail hst ⊢
  rw [Set.mem_Icc, autocorrelation_split q hp, autocorrelation_tail_decomposition q]
  have hfirst : π^2 / (72 * (q : ℝ)) =
      1 / (12 * (q : ℝ)) + (π^2 / 6 - 1) / (12 * (q : ℝ)) := by
    field_simp
    ring
  have hbound : (1 : ℝ) / (24 * (q : ℝ)^3) =
      1 / (48 * (q : ℝ)^3) + 1 / (48 * (q : ℝ)^3) := by
    field_simp
    ring
  rw [hfirst, hbound]
  constructor
  · linarith only [htail.1, hst.1, hfront]
  · linarith only [htail.2, hst.2, hfront]

end D5.S3.Observer.Hilbert.NymanAutocorrelationEnclosure
