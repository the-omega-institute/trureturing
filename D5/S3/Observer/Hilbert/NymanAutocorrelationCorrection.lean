/- GID: D5/S3/Observer/Hilbert/NymanAutocorrelationCorrection
   generality: G
   mirror-B: D5/B/S3/Observer/Hilbert/NymanAutocorrelationCorrection
   mirror-E: none(waiver:universal-hilbert-theorem)
   anchors: []
   utility: none
   digest: The reciprocal-integer autocorrelation has a signed cubic remainder. -/

import D5.S3.Observer.Hilbert.NymanAutocorrelationEnclosure
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.ZetaValues

/-! The fine-cell kernel and the first Stirling step determine a signed cubic remainder. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Observer.Hilbert.NymanAutocorrelationCorrection

open Set MeasureTheory Filter Real Stirling
open D5.S3.Constants.InnerProducts.FractionalReciprocalInnerProduct
open D5.S3.Observer.Hilbert.NymanAutocorrelationEnclosure
open D5.S3.Observer.Hilbert.NymanPowerSymbol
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
  have hlinear (x : ℝ) : HasDerivAt (fun t : ℝ => 1-t) (-1) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
  have hQ (x : ℝ) : HasDerivAt Q (Q' x) x := by
    convert (((hasDerivAt_id' x).pow 2).mul ((hlinear x).pow 2)).div_const 24 using 1
    simp [Q']
    ring
  have hQ' (x : ℝ) : HasDerivAt Q' (P x + 1/12) x := by
    have hdouble : HasDerivAt (fun t : ℝ => 1-2*t) (-2) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).const_mul 2)
    convert (((hasDerivAt_id' x).mul (hlinear x)).mul hdouble).div_const 12 using 1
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
  have htel (v : ℝ → ℝ) :
      (∑ k ∈ Finset.range q, (v (a (k+1)) - v (a k))) = v (a q) - v (a 0) := by
    simpa only [Function.comp_apply] using Finset.sum_range_sub (v ∘ a) q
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
  rw [hfirst, show (1 : ℝ) / (24 * (q : ℝ)^3) = 2 * (1 / (48 * (q : ℝ)^3)) by ring]
  exact ⟨by linarith only [htail.1, hst.1, hfront],
    by linarith only [htail.2, hst.2, hfront]⟩

end D5.S3.Observer.Hilbert.NymanAutocorrelationCorrection
