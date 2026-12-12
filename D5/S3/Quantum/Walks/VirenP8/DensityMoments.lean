/- GID: D5/S3/Quantum/Walks/VirenP8/DensityMoments
   generality: I
   mirror-B: none(waiver:included-in-viren-p8-explicit-density-blueprint)
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: A squared-sinc density realizing the exact discrete-sine cosine moments. -/

import D5.S3.Quantum.Walks.VirenP8.DensitySpectrum
import D5.S3.Analytic.Fourier.AngularFejerKernel

/-! A squared-sinc density realizing the exact discrete-sine cosine moments. -/

set_option autoImplicit false

open MeasureTheory Set
open scoped BigOperators
open D5.S3.Analytic.Fourier.AngularFejerKernel

namespace D5.S3.Quantum.Walks.VirenP8.ExplicitDensity

noncomputable section

private abbrev Triple := ℤ × ℤ × ℤ
private abbrev Mode := Fin 8
private def plus (k l : Triple) : Triple := (k.1+l.1,k.2.1+l.2.1,k.2.2+l.2.2)
private def minus (k : Triple) : Triple := (-k.1,-k.2.1,-k.2.2)
private def zero : Triple := (0,0,0)
private def first : Fin 7 → Triple :=
  ![(0,0,0),(2,1,0),(-2,-1,0),(1,2,0),(-1,-2,0),(1,-1,0),(-1,1,0)]
private def second : Fin 7 → Triple :=
  ![(0,0,0),(1,1,-1),(-1,-1,1),(1,0,1),(-1,0,-1),(0,1,1),(0,-1,-1)]
private def modes : Mode → Triple :=
  ![(1,1,0),(1,0,0),(0,0,1),(0,1,0),(0,-1,0),(0,0,-1),(-1,0,0),(-1,-1,0)]
private def w (n : ℤ) (i : Fin 7) : ℤ := if i = 0 then n else -1
private def shift (r s : Mode) : Triple := plus (modes r) (minus (modes s))
private def idx (i j : Fin 7) (r s : Mode) : Triple := plus (plus (first i) (second j)) (shift r s)
private def desired (r s : Mode) : ℤ := if r = s then 48 else if r.val % 2 = s.val % 2 then -6 else 0

private def freq (x y z : ℝ) (k : Triple) : ℝ := k.1*x + k.2.1*y + k.2.2*z

private theorem freq_plus (x y z : ℝ) (k l : Triple) :
    freq x y z (plus k l) = freq x y z k + freq x y z l := by
  simp only [freq, plus, Int.cast_add]
  ring

private theorem freq_minus (x y z : ℝ) (k : Triple) :
    freq x y z (minus k) = -freq x y z k := by
  simp only [freq, minus, Int.cast_neg]
  ring

private def P (x y z : ℝ) : ℝ :=
  (1 - (Real.cos (2*x+y) + Real.cos (x+2*y) + Real.cos (x-y))/4) *
  (1 - (Real.cos (x+y-z) + Real.cos (x+z) + Real.cos (y+z))/3)

private theorem P_nonneg (x y z : ℝ) : 0 ≤ P x y z := by
  unfold P
  apply mul_nonneg
  · linarith [Real.cos_le_one (2*x+y), Real.cos_le_one (x+2*y), Real.cos_le_one (x-y)]
  · linarith [Real.cos_le_one (x+y-z), Real.cos_le_one (x+z), Real.cos_le_one (y+z)]

private def ch (x : ℝ) : ℂ := Complex.exp ((x : ℂ)*Complex.I)

private theorem ch_add (x y : ℝ) : ch (x+y) = ch x * ch y := by
  simp only [ch, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem ch_pair (x : ℝ) : ch x + ch (-x) = 2 * (Real.cos x : ℂ) := by
  have h (t : ℝ) : ch t = (Real.cos t : ℂ) + (Real.sin t : ℂ)*Complex.I := by
    rw [ch, Complex.exp_mul_I]
    simp
  rw [h, h, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private theorem ch_zero : ch 0 = 1 := by simp [ch]

private theorem left_factor (x y z : ℝ) :
    (∑ i : Fin 7, (w 8 i : ℂ) * ch (freq x y z (first i))) =
    8 - 2*((Real.cos (2*x+y) : ℂ)+(Real.cos (x+2*y) : ℂ)+(Real.cos (x-y) : ℂ)) := by
  calc
    _ = 8 - (ch (2*x+y)+ch (-(2*x+y))) -
        (ch (x+2*y)+ch (-(x+2*y))) - (ch (x-y)+ch (-(x-y))) := by
      norm_num [Fin.sum_univ_succ, w, first, freq, Matrix.cons_val_zero, Matrix.cons_val_succ]
      rw [ch_zero]
      ring_nf
    _ = _ := by simp only [ch_pair]; ring

private theorem right_factor (x y z : ℝ) :
    (∑ i : Fin 7, (w 6 i : ℂ) * ch (freq x y z (second i))) =
    6 - 2*((Real.cos (x+y-z) : ℂ)+(Real.cos (x+z) : ℂ)+(Real.cos (y+z) : ℂ)) := by
  calc
    _ = 6 - (ch (x+y-z)+ch (-(x+y-z))) -
        (ch (x+z)+ch (-(x+z))) - (ch (y+z)+ch (-(y+z))) := by
      norm_num [Fin.sum_univ_succ, w, second, freq, Matrix.cons_val_zero, Matrix.cons_val_succ]
      rw [ch_zero]
      ring_nf
    _ = _ := by simp only [ch_pair]; ring

private theorem expansion (x y z : ℝ) (r s : Mode) :
    (P x y z : ℂ) * ch (freq x y z (shift r s)) =
    (∑ i : Fin 7, ∑ j : Fin 7, (w 8 i : ℂ) * (w 6 j : ℂ) *
      ch (freq x y z (idx i j r s)))/48 := by
  simp only [idx, freq_plus, ch_add]
  have h :
      (∑ i : Fin 7, ∑ j : Fin 7, (w 8 i : ℂ) * (w 6 j : ℂ) *
        ((ch (freq x y z (first i)) * ch (freq x y z (second j))) *
          ch (freq x y z (shift r s)))) =
      (∑ i : Fin 7, (w 8 i : ℂ) * ch (freq x y z (first i))) *
      (∑ j : Fin 7, (w 6 j : ℂ) * ch (freq x y z (second j))) *
      ch (freq x y z (shift r s)) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [h, left_factor, right_factor, P]
  push_cast
  ring

def a : ℝ := 2 * Real.cos (2 * Real.pi / 9)
def b : ℝ := 2 * Real.cos (4 * Real.pi / 9)

private theorem b_eq : b = a ^ 2 - 2 := by
  unfold a b
  rw [show 4 * Real.pi / 9 = 2 * (2 * Real.pi / 9) by ring, Real.cos_two_mul]
  ring

private def cubic (x : ℝ) : ℝ := x ^ 3 - 3 * x + 1

private theorem a_cubic : cubic a = 0 := by
  have h := Real.cos_three_mul (2 * Real.pi / 9)
  rw [show 3 * (2 * Real.pi / 9) = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three] at h
  unfold cubic a
  linear_combination -2 * h

private theorem cubic_strictMono : StrictMonoOn cubic (Set.Ici 1) := by
  intro x hx y _ hxy
  change 1 ≤ x at hx
  have hy : 1 < y := hx.trans_lt hxy
  have hx2 : 1 ≤ x ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x + 1 by linarith)]
  have hy2 : 1 < y ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hy) (show 0 < y + 1 by linarith)]
  have hxy1 : 1 ≤ x * y := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ y by linarith)]
  have hfactor : 0 < (y - x) * (y ^ 2 + y * x + x ^ 2 - 3) := by
    apply mul_pos (sub_pos.mpr hxy)
    linarith [mul_comm y x]
  unfold cubic
  linear_combination hfactor

private theorem a_bounds : (15320888 : ℝ) / 10000000 < a ∧ a < 15320890 / 10000000 := by
  have hpi := Real.pi_pos
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ 2 * Real.pi / 9 by linarith)
    (show Real.pi / 3 ≤ Real.pi by linarith)
    (show 2 * Real.pi / 9 ≤ Real.pi / 3 by linarith)
  rw [Real.cos_pi_div_three] at hcos
  have ha : a ∈ Set.Ici (1 : ℝ) := by
    change 1 ≤ 2 * Real.cos (2 * Real.pi / 9)
    linarith
  have hlo : cubic (15320888 / 10000000) < 0 := by norm_num [cubic]
  have hhi : 0 < cubic (15320890 / 10000000) := by norm_num [cubic]
  constructor
  · by_contra! h
    have := cubic_strictMono.monotoneOn ha
      (show (15320888 : ℝ) / 10000000 ∈ Set.Ici 1 by norm_num) h
    linarith [a_cubic]
  · by_contra! h
    have := cubic_strictMono.monotoneOn
      (show (15320890 : ℝ) / 10000000 ∈ Set.Ici 1 by norm_num) ha h
    linarith [a_cubic]

private theorem a_scaled : |1000000 * a - 1532089| ≤ 1 := by
  have ⟨hlo, hhi⟩ := a_bounds
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem b_scaled : |1000000 * b - 347296| ≤ 1 := by
  have ⟨hlo, hhi⟩ := a_bounds
  have hpos : 0 ≤ a := by linarith
  have hl := mul_le_mul (le_of_lt hlo) (le_of_lt hlo)
    (show 0 ≤ (15320888 : ℝ) / 10000000 by norm_num) hpos
  have hh := mul_le_mul (le_of_lt hhi) (le_of_lt hhi) hpos
    (show 0 ≤ (15320890 : ℝ) / 10000000 by norm_num)
  rw [b_eq, pow_two]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private def centered (i : Fin 21) : ℤ := (i.val : ℤ) - 10

private def numerator (u v : ℤ) : ℤ := 1532089 * u + 347296 * v

private theorem exists_centered (u : ℤ) (hu : |u| ≤ 10) : ∃ i, centered i = u := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hu
  let i : Fin 21 := ⟨(u + 10).toNat, by omega⟩
  exact ⟨i, by dsimp [centered, i]; omega⟩

private theorem integer_gap (u v w : ℤ) (hu : |u| ≤ 10) (hv : |v| ≤ 10)
    (hne : (u, v, w) ≠ (0, 0, 0)) :
    2500 ≤ |numerator u v + 1000000 * w| := by
  obtain ⟨i, hi⟩ := exists_centered u hu
  obtain ⟨j, hj⟩ := exists_centered v hv
  -- The residue check covers every integer shift at once.
  have residue_bounds (i j : Fin 21) :
      (centered i, centered j) = (0, 0) ∨
        (2500 ≤ numerator (centered i) (centered j) % 1000000 ∧
          numerator (centered i) (centered j) % 1000000 ≤ 997500) := by
    decide +revert
  have h := residue_bounds i j
  rw [hi, hj] at h
  rcases h with hzero | ⟨hlo, hhi⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzero
    have hw : w ≠ 0 := fun hw => hne (by rw [hw])
    have hw' : 0 < |w| := abs_pos.mpr hw
    simp only [numerator, mul_zero, add_zero, zero_add, abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 1000000)]
    omega
  · let n := numerator u v + 1000000 * w
    have hmod : n % 1000000 = numerator u v % 1000000 := Int.add_mul_emod_self_left ..
    rw [← hmod] at hlo hhi
    change 2500 ≤ |n|
    by_contra! hsmall
    have hn := abs_lt.mp hsmall
    omega

private theorem separation_box (u v w : ℤ) (hu : |u| ≤ 10) (hv : |v| ≤ 10)
    (hne : (u, v, w) ≠ (0, 0, 0)) :
    (1 : ℝ) / 512 < |(u : ℝ) * a + (v : ℝ) * b + (w : ℝ)| := by
  have hint := integer_gap u v w hu hv hne
  have hu' : |(u : ℝ)| ≤ 10 := by exact_mod_cast hu
  have hv' : |(v : ℝ)| ≤ 10 := by exact_mod_cast hv
  have hsum : (2500 : ℝ) ≤ |1532089 * (u : ℝ) + 347296 * (v : ℝ) + 1000000 * (w : ℝ)| := by
    unfold numerator at hint
    exact_mod_cast hint
  have he₁ := mul_le_mul hu' a_scaled (abs_nonneg _) (show (0 : ℝ) ≤ 10 by norm_num)
  have he₂ := mul_le_mul hv' b_scaled (abs_nonneg _) (show (0 : ℝ) ≤ 10 by norm_num)
  let x : ℝ := 1000000 * ((u : ℝ) * a + (v : ℝ) * b + (w : ℝ))
  let e : ℝ := (u : ℝ) * (1000000 * a - 1532089) + (v : ℝ) * (1000000 * b - 347296)
  have he : |e| ≤ 20 := by
    calc
      |e| ≤ _ := abs_add_le _ _
      _ ≤ 20 := by rw [abs_mul, abs_mul]; linarith
  have hxe : 2500 ≤ |x - e| := by
    dsimp [x, e]
    convert hsum using 2
    ring
  have htriangle : |x - e| ≤ |x| + |e| := by simpa using abs_sub_le x 0 e
  have habs : |x| = 1000000 * |(u : ℝ) * a + (v : ℝ) * b + (w : ℝ)| := by
    simp [x, abs_mul]
  linarith

private def weight (k : Triple) : ℤ := 2 * |k.1| + 2 * |k.2.1| + |k.2.2|

private theorem separation_weight (k : Triple) (hne : k ≠ zero) (hk : weight k ≤ 21) :
    (1 : ℝ) / 512 < |freq a b 1 k| := by
  obtain ⟨u, v, w⟩ := k
  change 2 * |u| + 2 * |v| + |w| ≤ 21 at hk
  have hu := abs_nonneg u
  have hv := abs_nonneg v
  have hw := abs_nonneg w
  simpa [freq] using separation_box u v w (by omega) (by omega) hne

private abbrev FactorIndex := Fin 7 × Fin 7

private def productIndex (q : FactorIndex) : Triple := plus (first q.1) (second q.2)

private theorem weight_plus_le (k l : Triple) : weight (plus k l) ≤ weight k + weight l := by
  unfold weight plus
  dsimp
  have h₁ := abs_add_le k.1 l.1
  have h₂ := abs_add_le k.2.1 l.2.1
  have h₃ := abs_add_le k.2.2 l.2.2
  omega

private theorem weight_minus (k : Triple) : weight (minus k) = weight k := by
  simp [weight, minus]

private theorem first_weight (i : Fin 7) : weight (first i) ≤ 6 := by decide +revert

private theorem second_weight (j : Fin 7) : weight (second j) ≤ 5 := by decide +revert

private theorem mode_weight (r : Mode) : weight (modes r) ≤ 4 := by decide +revert

private theorem product_weight_le (q : FactorIndex) : weight (productIndex q) ≤ 11 := by
  have h := weight_plus_le (first q.1) (second q.2)
  change weight (productIndex q) ≤ _ at h
  have h₁ := first_weight q.1
  have h₂ := second_weight q.2
  omega

private theorem shift_weight (r s : Mode) : weight (shift r s) ≤ 8 := by
  have h := weight_plus_le (modes r) (minus (modes s))
  change weight (shift r s) ≤ _ at h
  rw [weight_minus] at h
  have hr := mode_weight r
  have hs := mode_weight s
  omega

/-- Every nonzero term of the factor expansion after multiplication by a Bohr character. -/
private theorem index_separation (i j : Fin 7) (r s : Mode) (hne : idx i j r s ≠ zero) :
    (1 : ℝ) / 512 < |freq a b 1 (idx i j r s)| := by
  apply separation_weight _ hne
  have h := weight_plus_le (productIndex (i, j)) (shift r s)
  change weight (idx i j r s) ≤ _ at h
  have hp := product_weight_le (i, j)
  have hs := shift_weight r s
  omega

private theorem first_eigenvalue : 2 * Real.cos (Real.pi / 9) = a + b := by
  have h := Real.cos_add_cos (2 * Real.pi / 9) (4 * Real.pi / 9)
  rw [show (2 * Real.pi / 9 + 4 * Real.pi / 9) / 2 = Real.pi / 3 by ring,
    show (2 * Real.pi / 9 - 4 * Real.pi / 9) / 2 = -(Real.pi / 9) by ring,
    Real.cos_pi_div_three, Real.cos_neg] at h
  unfold a b
  linarith

private theorem eigVal_reverse (r : Mode) : eigVal r.rev = -eigVal r := by
  unfold eigVal
  have hr : ((r.rev.val : ℕ) : ℝ) + (r.val : ℝ) = 7 := by
    have h : r.rev.val + r.val = 7 := by simp [Fin.val_rev]; omega
    exact_mod_cast h
  rw [show ((r.rev.val : ℝ) + 1) * Real.pi / 9 =
      Real.pi - ((r.val : ℝ) + 1) * Real.pi / 9 by
    linear_combination (Real.pi / 9) * hr, Real.cos_pi_sub]
  ring

private theorem mode_frequency (r : Mode) : freq a b 1 (modes r) = eigVal r := by
  have h0 : eigVal 0 = a + b := by simpa [eigVal] using first_eigenvalue
  have h1 : eigVal 1 = a := by norm_num [eigVal, a]
  have h2 : eigVal 2 = 1 := by
    norm_num [eigVal]
    rw [show 3 * Real.pi / 9 = Real.pi / 3 by ring, Real.cos_pi_div_three]
    norm_num
  have h3 : eigVal 3 = b := by norm_num [eigVal, b]
  have h4 : eigVal 4 = -b := (eigVal_reverse 3).trans (congrArg Neg.neg h3)
  have h5 : eigVal 5 = -1 := (eigVal_reverse 2).trans (congrArg Neg.neg h2)
  have h6 : eigVal 6 = -a := (eigVal_reverse 1).trans (congrArg Neg.neg h1)
  have h7 : eigVal 7 = -a - b := by
    rw [show eigVal 7 = -eigVal 0 from eigVal_reverse 0, h0]
    ring
  fin_cases r
  all_goals norm_num [freq, modes, Matrix.cons_val_succ, Matrix.cons_val_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, sub_eq_add_neg]

private theorem shift_frequency (r s : Mode) :
    freq a b 1 (shift r s) = eigVal r - eigVal s := by
  simp only [shift, freq_plus, freq_minus, mode_frequency, sub_eq_add_neg]

/-- The half-bandwidth of the squared-sinc window. -/
def eta : ℝ := 1 / 1024

/-- The density on the positive time axis. -/
def density (t : ℝ) : ℝ :=
  2 * (eta / Real.pi) * Real.sinc (eta * t) ^ 2 * P (a * t) (b * t) t

private def window : ℝ → ℝ := K (2 * eta)

private theorem eta_pos : 0 < eta := by norm_num [eta]

private theorem window_eq (t : ℝ) :
    window t = eta / Real.pi * Real.sinc (eta * t) ^ 2 := by
  unfold window K
  rw [show 2 * eta * t / 2 = eta * t by ring,
    show 2 * eta / (2 * Real.pi) = eta / Real.pi by ring]

private theorem window_even : Function.Even window := by
  intro t
  simp only [window_eq, mul_neg, Real.sinc_neg]

private theorem window_integrable : Integrable window :=
  (fejer_law (mul_pos (by norm_num) eta_pos)).2.1

private theorem window_cosine (ω : ℝ) :
    (∫ t : ℝ, window t * Real.cos (ω * t)) = phi (2 * eta) ω := by
  obtain ⟨_, hi, _, hft, _⟩ := fejer_law (b := 2 * eta) (mul_pos (by norm_num) eta_pos)
  change Integrable window at hi
  change ∀ t, aft window t = (phi (2 * eta) t : ℂ) at hft
  calc
    _ = ∫ t : ℝ, Real.cos (ω * t) * window (0 - t) := by
      apply integral_congr_ae
      exact ae_of_all _ fun t => by
        change window t * Real.cos (ω * t) = Real.cos (ω * t) * window (0 - t)
        rw [zero_sub, window_even t, mul_comm]
    _ = _ := by
      simpa only [mul_zero, Real.cos_zero, mul_one] using cosine_convolution hi hft ω 0

private theorem density_nonneg (t : ℝ) : 0 ≤ density t := by
  unfold density
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg eta_pos.le Real.pi_pos.le)) (sq_nonneg _))
    (P_nonneg _ _ _)

private theorem density_smooth : ContDiffOn ℝ ⊤ density (Ioi 0) := by
  have harg : ContDiff ℝ ⊤ (fun t : ℝ => eta * t) := by fun_prop
  have hsin : ContDiff ℝ ⊤ (fun t : ℝ => Real.sin (eta * t)) := by fun_prop
  have hsinc : ContDiffOn ℝ ⊤ (fun t : ℝ => Real.sinc (eta * t)) (Ioi 0) :=
    (hsin.contDiffOn.div harg.contDiffOn
      (fun t ht => (mul_pos eta_pos (mem_Ioi.mp ht)).ne')).congr
      (fun t ht => Real.sinc_of_ne_zero (mul_pos eta_pos (mem_Ioi.mp ht)).ne')
  have hP : ContDiff ℝ ⊤ (fun t : ℝ => P (a * t) (b * t) t) := by
    unfold P
    fun_prop
  exact (contDiffOn_const.mul (hsinc.pow 2)).mul hP.contDiffOn

private theorem freq_time (t : ℝ) (k : Triple) :
    freq (a * t) (b * t) t k = freq a b 1 k * t := by
  unfold freq
  ring

private theorem cosine_expansion (t : ℝ) (r s : Mode) :
    P (a * t) (b * t) t * Real.cos ((eigVal r - eigVal s) * t) =
      (∑ i : Fin 7, ∑ j : Fin 7, (w 8 i : ℝ) * (w 6 j : ℝ) *
        Real.cos (freq a b 1 (idx i j r s) * t)) / 48 := by
  have h := congrArg Complex.re (expansion (a * t) (b * t) t r s)
  simpa only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.intCast_re, Complex.intCast_im, Complex.div_ofNat_re, Complex.re_sum, zero_mul,
    mul_zero, sub_zero, add_zero, ch, Complex.exp_ofReal_mul_I_re, freq_time,
    shift_frequency] using h

private def fullMoment (r s : Mode) (t : ℝ) : ℝ :=
  window t * P (a * t) (b * t) t * Real.cos ((eigVal r - eigVal s) * t)

private def momentTerm (r s : Mode) (i j : Fin 7) (t : ℝ) : ℝ :=
  ((w 8 i : ℝ) * (w 6 j : ℝ)) * (window t * Real.cos (freq a b 1 (idx i j r s) * t))

private theorem fullMoment_expand (r s : Mode) (t : ℝ) :
    fullMoment r s t = (∑ i : Fin 7, ∑ j : Fin 7, momentTerm r s i j t) / 48 := by
  calc
    _ = window t * (P (a * t) (b * t) t *
          Real.cos ((eigVal r - eigVal s) * t)) := by
      unfold fullMoment
      rw [mul_assoc]
    _ = _ := by
      rw [cosine_expansion, ← mul_div_assoc]
      simp only [Finset.mul_sum, momentTerm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

private theorem window_cosine_integrable (ω : ℝ) :
    Integrable (fun t : ℝ => window t * Real.cos (ω * t)) := by
  apply window_integrable.mul_bdd (c := 1) (by fun_prop)
  exact ae_of_all _ fun t => by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (ω * t)

private theorem momentTerm_integrable (r s : Mode) (i j : Fin 7) :
    Integrable (momentTerm r s i j) :=
  (window_cosine_integrable _).const_mul _

private theorem integral_momentTerm (r s : Mode) (i j : Fin 7) :
    (∫ t : ℝ, momentTerm r s i j t) =
      ((if idx i j r s = zero then w 8 i * w 6 j else 0 : ℤ) : ℝ) := by
  change (∫ t : ℝ, ((w 8 i : ℝ) * (w 6 j : ℝ)) *
    (window t * Real.cos (freq a b 1 (idx i j r s) * t))) = _
  rw [integral_const_mul, window_cosine]
  by_cases h : idx i j r s = zero
  · rw [h, ite_eq_left (rfl : zero = zero)]
    simp [freq, zero, phi]
  · rw [ite_eq_right h, phi_eq_zero (b := 2 * eta) (mul_pos (by norm_num) eta_pos)]
    · simp
    · have hgap := (index_separation i j r s h).le
      norm_num [eta] at hgap ⊢
      exact hgap

private theorem integral_fullMoment (r s : Mode) :
    (∫ t : ℝ, fullMoment r s t) = (desired r s : ℝ) / 48 := by
  simp_rw [fullMoment_expand]
  rw [integral_div, integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => momentTerm_integrable r s i j))]
  simp_rw [integral_finsetSum _ (fun j _ => momentTerm_integrable r s _ j), integral_momentTerm]
  have coefficient (r s : Mode) :
      (∑ i : Fin 7, ∑ j : Fin 7, if idx i j r s = zero then w 8 i * w 6 j else 0) =
        desired r s := by
    decide +revert
  simp only [← Int.cast_sum, coefficient]

private theorem fullMoment_even (r s : Mode) : Function.Even (fullMoment r s) := by
  intro t
  simp only [fullMoment_expand, momentTerm, window_even t, mul_neg, Real.cos_neg]

private theorem density_cosine_eq (r s : Mode) (t : ℝ) :
    density t * Real.cos ((eigVal r - eigVal s) * t) =
      2 * fullMoment r s t := by
  unfold density fullMoment
  rw [window_eq]
  ring

private theorem density_cosine_integrableOn (r s : Mode) :
    IntegrableOn (fun t : ℝ => density t * Real.cos ((eigVal r - eigVal s) * t))
      (Ioi 0) := by
  simp_rw [density_cosine_eq, fullMoment_expand]
  exact ((integrable_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun j _ => momentTerm_integrable r s i j).div_const 48
    |>.const_mul 2).integrableOn

/-- The exact positive-time cosine moments for all ordered pairs of path eigenvalues. -/
private theorem density_cosine_moment (r s : Mode) :
    (∫ t in Ioi (0 : ℝ), density t * Real.cos ((eigVal r - eigVal s) * t)) =
      target r s := by
  have he (t : ℝ) : fullMoment r s |t| = fullMoment r s t := by
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht, fullMoment_even r s t]
  simp_rw [density_cosine_eq]
  rw [integral_const_mul, ← integral_comp_abs, integral_congr_ae (ae_of_all _ he),
    integral_fullMoment]
  unfold desired target
  split_ifs <;> norm_num

private theorem density_integrableOn : IntegrableOn density (Ioi 0) := by
  simpa only [sub_self, zero_mul, Real.cos_zero, mul_one] using density_cosine_integrableOn 0 0

/-- Analytic properties and exact cosine moments of the explicit time density. -/
theorem density_spec :
    (∀ t : ℝ, 0 ≤ density t) ∧
    ContDiffOn ℝ ⊤ density (Ioi 0) ∧
    IntegrableOn density (Ioi 0) ∧
    (∀ r s : Fin 8, (∫ t in Ioi (0 : ℝ), density t *
      Real.cos ((eigVal r - eigVal s) * t)) = target r s) :=
  ⟨density_nonneg, density_smooth, density_integrableOn, density_cosine_moment⟩

end

end D5.S3.Quantum.Walks.VirenP8.ExplicitDensity
