/- GID: D5/S3/Observer/Hilbert/NymanAutocorrelationEnclosure
   generality: G
   mirror-B: D5/B/S3/Observer/Hilbert/NymanAutocorrelationEnclosure
   mirror-E: none(waiver:universal-hilbert-theorem)
   anchors: []
   utility: none
   digest: Reciprocal-integer autocorrelations have a bounded logarithmic approximation. -/

import D5.S3.Observer.Hilbert.NymanPowerPhase
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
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
open D5.S3.Observer.Hilbert.NymanPowerPhase D5.S3.Observer.Hilbert.NymanPowerSymbol
open scoped BigOperators Interval Topology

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




private theorem centered_fractional_tail_enclosure (q : ℕ) (hq : 0 < q) :
    let e : ℝ := ∫ u in Ioi (1 : ℝ),
      (Int.fract ((q : ℝ) * u) - 1 / 2) * (Int.fract u / u ^ 2)
    0 ≤ e ∧ e ≤ 1 / (8 * (q : ℝ)) := by
  let f := fun u : ℝ => (Int.fract ((q : ℝ) * u) - 1 / 2) * (Int.fract u / u ^ 2)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hf : Measurable f := by
    dsimp only [f]
    fun_prop
  have hint : IntegrableOn f (Ioi (1 : ℝ)) := by
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).mono'
      hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 ≤ u := le_of_lt (zero_lt_one.trans hu)
    change |(Int.fract ((q : ℝ) * u) - 1 / 2) * (Int.fract u / u ^ 2)| ≤ u ^ (-2 : ℝ)
    rw [abs_mul, abs_of_nonneg (div_nonneg (Int.fract_nonneg u) (sq_nonneg u)),
      Real.rpow_neg hu0, Real.rpow_two]
    have habs : |Int.fract ((q : ℝ) * u) - 1 / 2| ≤ 1 := by
      exact abs_le.mpr ⟨by linarith [Int.fract_nonneg ((q : ℝ) * u)],
        by linarith [Int.fract_lt_one ((q : ℝ) * u)]⟩
    calc
      _ ≤ 1 * (Int.fract u / u ^ 2) :=
        mul_le_mul_of_nonneg_right habs (div_nonneg (Int.fract_nonneg _) (sq_nonneg _))
      _ ≤ _ := by
        rw [one_mul, ← one_div]
        exact div_le_div_of_nonneg_right (Int.fract_lt_one u).le (sq_nonneg _)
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



private theorem fractional_div_sq_tail_integrable :
    IntegrableOn (fun u : ℝ => Int.fract u / u ^ 2) (Ioi (1 : ℝ)) := by
  have hm : Measurable (fun u : ℝ => Int.fract u / u ^ 2) := by fun_prop
  refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 ≤ u := (zero_lt_one.trans hu).le
  rw [Real.norm_of_nonneg (div_nonneg (Int.fract_nonneg u) (sq_nonneg u)),
    Real.rpow_neg hu0, Real.rpow_two, ← one_div]
  exact div_le_div_of_nonneg_right (Int.fract_lt_one u).le (sq_nonneg u)

private theorem integral_fract_div_sq_tail :
    (∫ u : ℝ in Ioi 1, Int.fract u / u ^ 2) = 1 - Real.eulerMascheroniConstant := by
  let f := fun u : ℝ => Int.fract u / u ^ 2
  let x := fun k : ℕ => (k : ℝ) + 1
  have hxt : Tendsto x atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hx0 : x 0 = 1 := by simp [x]
  have hx1 (k : ℕ) : x (k + 1) = x k + 1 := by simp [x, Nat.cast_succ]
  have hx (k : ℕ) : 1 ≤ x k := by simp [x]
  have hint (k : ℕ) : IntervalIntegrable f volume (x k) (x (k + 1)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by rw [hx1]; linarith)).mpr
    exact fractional_div_sq_tail_integrable.mono_set (fun u hu => (hx k).trans_lt hu.1)
  have hterm (k : ℕ) :
      (∫ u in x k..x (k + 1), f u) = ZetaAsymptotics.term (k + 1) 1 := by
    unfold ZetaAsymptotics.term
    rw [show ((k + 1 : ℕ) : ℝ) = x k by simp [x], hx1]
    apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
    intro u hu
    have hfract : Int.fract u = u - x k := by
      have hxk : x k = ((k + 1 : ℕ) : ℝ) := by simp [x]
      have hlow : (0 : ℝ) ≤ u - ((k + 1 : ℕ) : ℝ) := sub_nonneg.mpr (hxk ▸ hu.1.le)
      have hupp : u - ((k + 1 : ℕ) : ℝ) < 1 := by linarith only [hu.2, hxk]
      rw [hxk]
      conv_lhs =>
        rw [show u = ((k + 1 : ℕ) : ℝ) + (u - ((k + 1 : ℕ) : ℝ)) by ring,
          Int.fract_natCast_add, Int.fract_eq_self.mpr ⟨hlow, hupp⟩]
    simp only [f, hfract, one_add_one_eq_two, Real.rpow_two]
  have hsum (n : ℕ) :
      (∑ k ∈ Finset.range n, ZetaAsymptotics.term (k + 1) 1) = ∫ u in (1 : ℝ)..x n, f u := by
    simp_rw [← hterm]
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hint k), hx0]
  have ha := intervalIntegral_tendsto_integral_Ioi (1 : ℝ) fractional_div_sq_tail_integrable hxt
  have hb := ZetaAsymptotics.term_tsum_one.tendsto_sum_nat
  simp_rw [hsum] at hb
  exact tendsto_nhds_unique ha hb

private theorem integrable_fract_div (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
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

private theorem integral_fract_div_log_factorial (n : ℕ) (hn : 1 ≤ n) :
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

private theorem log_stirlingSeq_uniform_upper (n : ℕ) (hn : 1 ≤ n) :
    Real.log (stirlingSeq n) ≤ Real.log (Real.sqrt Real.pi) + 1 / (12 * (n : ℝ)) := by
  let f (k : ℕ) := Real.log (stirlingSeq (k+1)) - 1 / (12 * ((k : ℝ)+1))
  have hmono : Monotone f := by
    refine monotone_nat_of_le_succ fun k => ?_
    have h := log_stirlingSeq_sdiff_le (k+1)
    push_cast at h
    simp only [f, Nat.cast_add, Nat.cast_one]
    have hd : 1 / (12 * ((k:ℝ)+1)) - 1 / (12 * ((k:ℝ)+1+1)) =
        1 / (12 * ((k:ℝ)+1) * ((k:ℝ)+1+1)) := by
      have h₁ : (k:ℝ)+1 ≠ 0 := by positivity
      have h₂ : (k:ℝ)+1+1 ≠ 0 := by positivity
      field_simp
      ring
    linarith only [h, hd]
  have hlog := (continuousAt_log (show Real.sqrt Real.pi ≠ 0 by positivity)).tendsto.comp
    (tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1))
  have hzero : Tendsto (fun k : ℕ => 1 / (12 * ((k : ℝ)+1))) atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (1/12 : ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, div_mul_eq_div_div, one_div, inv_mul_eq_div] using h
  have hlim : Tendsto f atTop (𝓝 (Real.log (Real.sqrt Real.pi))) := by
    simpa only [f, Function.comp_def, sub_zero] using hlog.sub hzero
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have h := hmono.ge_of_tendsto hlim k
  change Real.log (stirlingSeq (k+1)) - 1 / (12 * ((k:ℝ)+1)) ≤ _ at h
  push_cast
  linarith only [h]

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
  have hg : IntegrableOn g (Ioi (1 : ℝ)) := fractional_div_sq_tail_integrable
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
  rw [integral_fract_div_sq_tail]
  ring

/-- The scaled autocorrelation at a reciprocal integer exceeds its logarithmic main term by
at most the sum of the Stirling and centered tail bounds. -/
theorem autocorrelation_integer_enclosure (q : ℕ) (hq : 1 ≤ q) :
    let C := (1 - Real.eulerMascheroniConstant + Real.log (2 * Real.pi) + Real.log q) / 2
    0 ≤ (q : ℝ) * autocorrelation (q : ℝ)⁻¹ - C ∧
      (q : ℝ) * autocorrelation (q : ℝ)⁻¹ - C ≤ 5 / (24 * (q : ℝ)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have htail := centered_fractional_tail_enclosure q hq
  have hst := log_stirlingSeq_uniform_upper q hq
  have hstlo : log (sqrt π) ≤ log (stirlingSeq q) :=
    Real.log_le_log (by positivity) (sqrt_pi_le_stirlingSeq (by omega))
  have hlog : log (stirlingSeq q) - log (sqrt π) =
      (∫ t in 0..(q : ℝ), Int.fract t / t) - (log (2 * π) + log q) / 2 := by
    rw [log_stirlingSeq_formula, Real.log_div hqR.ne' (by positivity), log_exp,
      Real.log_sqrt Real.pi_nonneg, integral_fract_div_log_factorial q hq,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hqR.ne',
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) Real.pi_pos.ne']
    ring
  dsimp only
  rw [autocorrelation_split q hq, autocorrelation_tail_decomposition q]
  dsimp only at htail
  constructor
  · linarith only [htail.1, hstlo, hlog]
  · have hrat : (1 : ℝ) / (12 * q) + 1 / (8 * q) = 5 / (24 * q) := by
      field_simp [hqR.ne']
      ring
    linarith only [htail.2, hst, hlog, hrat]

end D5.S3.Observer.Hilbert.NymanAutocorrelationEnclosure
