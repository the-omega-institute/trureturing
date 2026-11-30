/- GID: D5/S3/Observer/Hilbert/NymanAllBasePhase
   generality: G
   mirror-B: D5/B/S3/Observer/Hilbert/NymanAllBasePhase
   mirror-E: none(waiver:universal-hilbert-theorem)
   anchors: []
   utility: none
   digest: The alternating phase gives the sharp synthesis bound for every integer base at least two. -/

import D5.S3.Observer.Hilbert.NymanAutocorrelationCorrection
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! The geometric correction dominates the odd-harmonic loss at every integer base. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Observer.Hilbert.NymanAllBasePhase

open Set Real
open scoped BigOperators Topology
open D5.S3.Observer.Hilbert.NymanPowerPhase D5.S3.Observer.Hilbert.NymanPowerSymbol
open D5.S3.Observer.Hilbert.NymanAutocorrelationCorrection

private theorem geometric_cosine_moments {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (T L θ : ℝ) :
    let t := Real.cos θ
    let D := 1 + r^2 - 2*r*t
    HasSum (fun k : ℕ => r^k * (T + (k : ℝ)*L) * Real.cos ((k : ℝ)*θ))
      (T * ((1-r*t)/D) + L * (r*((1+r^2)*t-2*r)/D^2)) := by
  let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  let t := Real.cos θ
  let u := Real.sin θ
  let D := 1 + r^2 - 2*r*t
  have hz : ‖z‖ < 1 := by
    simpa [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr₀,
      Complex.exp_ofReal_mul_I, Complex.norm_cos_add_sin_mul_I] using hr₁
  have hzr : z.re = r*t := by
    simp [z, t, Complex.exp_ofReal_mul_I_re, Complex.mul_re]
  have hzi : z.im = r*u := by
    simp [z, u, Complex.exp_ofReal_mul_I_im, Complex.mul_im]
  have hcircle : t^2 + u^2 = 1 := by
    dsimp [t, u]
    linarith only [Real.sin_sq_add_cos_sq θ]
  have hD : 0 < D := by
    dsimp [D, t]
    nlinarith [mul_nonneg hr₀ (sub_nonneg.mpr (Real.cos_le_one θ)), sq_pos_of_ne_zero (sub_ne_zero.mpr hr₁.ne')]
  have hnorm : Complex.normSq (1-z) = D := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, hzr, hzi]
    dsimp [D]
    linear_combination r^2 * hcircle
  have halg₀ : ((1-z)⁻¹).re = (1-r*t)/D := by
    simp only [← one_div, Complex.div_re, Complex.one_re, Complex.one_im, Complex.sub_re,
      hzr, hnorm]
    ring
  have hnorm₂ : Complex.normSq ((1-z)^2) = D^2 := by rw [pow_two, Complex.normSq_mul, hnorm, pow_two]
  have halg₁ : (z / (1-z)^2).re = r*((1+r^2)*t-2*r)/D^2 := by
    rw [Complex.div_re, hnorm₂, pow_two (1-z)]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, hzr, hzi]
    field_simp [hD.ne']
    linear_combination (r^3*t-2*r^2) * hcircle
  have hpow (k : ℕ) : (z^k).re = r^k * Real.cos ((k : ℝ)*θ) := by
    have hexp : (Complex.exp ((θ : ℂ) * Complex.I))^k =
        Complex.exp ((((k : ℝ)*θ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_nat_mul]
      push_cast
      rw [mul_assoc]
    dsimp only [z]
    rw [mul_pow, hexp, ← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.exp_ofReal_mul_I_re]
  have hs := ((hasSum_geometric_of_norm_lt_one hz).mul_left (T : ℂ)).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one hz).mul_left (L : ℂ))
  have hs' := Complex.hasSum_re hs
  dsimp only
  convert hs' using 1
  · ext k
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, hpow]
    ring
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, halg₀, halg₁]
    rfl

private theorem log_reciprocal_bound {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    -2 * Real.log r ≤ r⁻¹ - r := by
  have h := Real.sinh_le_self_iff.mpr (Real.log_nonpos hr.le hr')
  rw [Real.sinh_log hr] at h
  linarith

private theorem cosine_moment_gap {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    {T L : ℝ} (hT : 2 ≤ T) (hL : 0 ≤ L) (hL' : L ≤ r⁻¹-r) (θ : ℝ) :
    let t := Real.cos θ
    let D := 1 + r^2 - 2*r*t
    let H := r*(1-r)/((1+r)*D)
    let F := fun x : ℝ => T*((1-r*x)/(1+r^2-2*r*x)) +
      L*(r*((1+r^2)*x-2*r)/(1+r^2-2*r*x)^2)
    0 ≤ F t - F (-1) := by
  dsimp only
  let t := Real.cos θ
  let D := 1 + r^2 - 2*r*t
  let H := r*(1-r)/((1+r)*D)
  let K := (1-4*r+r^2)/(1-r^2)
  have hD : 0 < D := by
    dsimp [D, t]
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr (Real.cos_le_one θ)),
      sq_pos_of_ne_zero (sub_ne_zero.mpr hr'.ne')]
  have hrD : 0 < 1-r^2 := by
    nlinarith [mul_pos (sub_pos.mpr hr') (show 0 < 1+r by positivity)]
  have ht : 0 ≤ 1+t := by dsimp [t]; linarith [Real.neg_one_le_cos θ]
  have hdel : T*((1-r*t)/D) + L*(r*((1+r^2)*t-2*r)/D^2) -
      (T*(1/(1+r)) + L*(-r/(1+r)^2)) =
      (1+t)*H*(T + L*(K + 2*r*(1-r)*(1+t)/((1+r)*D))) := by
    dsimp only [H, K]
    generalize hd : D = d
    have hd₀ : d ≠ 0 := by rw [← hd]; exact hD.ne'
    field_simp [hd₀, hrD.ne', show 1+r ≠ 0 by positivity]
    rw [← hd]
    dsimp [D]
    ring
  have hbase : 0 ≤ T + L*K := by
    by_cases hk : 0 ≤ K
    · linarith [mul_nonneg hL hk]
    · have hlower := mul_le_mul_of_nonpos_right hL' (le_of_not_ge hk)
      have hrK : (r⁻¹-r)*K = r+r⁻¹-4 := by
        dsimp [K]
        field_simp [hr.ne', hrD.ne']
        ring
      have hridge : 2 ≤ r+r⁻¹ := by
        have hh : (2 : ℝ) - r ≤ 1 / r := by
          apply (le_div_iff₀ hr).mpr
          nlinarith only [sq_nonneg (r-1)]
        simpa [one_div] using (sub_le_iff_le_add'.mp hh)
      rw [hrK] at hlower
      nlinarith only [hlower, hridge, hT]
  have hplus : 0 ≤ 2*r*(1-r)*(1+t)/((1+r)*D) :=
    div_nonneg (mul_nonneg (by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr'.le)]) ht)
      (by positivity)
  have hH : 0 ≤ H := div_nonneg (mul_nonneg hr.le (sub_nonneg.mpr hr'.le)) (by positivity)
  have hd₀ : (1-r*(-1 : ℝ))/(1+r^2-2*r*(-1 : ℝ)) = 1/(1+r) := by
    rw [show 1+r^2-2*r*(-1 : ℝ) = (1+r)^2 by ring]
    field_simp [show 1+r ≠ 0 by positivity]
    ring
  have hd₁ : r*((1+r^2)*(-1 : ℝ)-2*r)/(1+r^2-2*r*(-1 : ℝ))^2 = -r/(1+r)^2 := by
    rw [show 1+r^2-2*r*(-1 : ℝ) = (1+r)^2 by ring]
    field_simp [show 1+r ≠ 0 by positivity]
    ring
  rw [hd₀, hd₁]
  change 0 ≤ T*((1-r*t)/D) + L*(r*((1+r^2)*t-2*r)/D^2) -
    (T*(1/(1+r)) + L*(-r/(1+r)^2))
  rw [hdel]
  exact mul_nonneg (mul_nonneg ht hH) (by nlinarith only [hbase, mul_nonneg hL hplus])

private theorem geometric_correction_gap {r : ℝ} (hr : 0 ≤ r) (hr₃ : r^3 ≤ 3/8) (θ : ℝ) :
    let s := r^3
    let t := Real.cos θ
    let C := π^2/36
    let D := 1+s^2-2*s*t
    (1+t)*r^3/20 ≤ C*((1-s*t)/D) - C*((1-s*(-1))/(1+s^2-2*s*(-1))) := by
  dsimp only
  let s := r^3
  let t := Real.cos θ
  let C := π^2/36
  let D := 1+s^2-2*s*t
  have hs : 0 ≤ s := pow_nonneg hr _
  have ht₀ : -1 ≤ t := Real.neg_one_le_cos θ
  have ht₁ : t ≤ 1 := Real.cos_le_one θ
  have ht : 0 ≤ 1+t := by linarith
  have hs' : s ≤ 3/8 := hr₃
  have hd : 0 < D := by
    dsimp [D]
    nlinarith [mul_nonneg hs (sub_nonneg.mpr ht₁), sq_nonneg (s-3/8)]
  have hD : D ≤ (1+s)^2 := by
    dsimp [D]
    nlinarith [mul_nonneg hs ht]
  have hC : 1/4 ≤ C := by
    dsimp [C]
    nlinarith [Real.pi_gt_three, sq_nonneg (π-3)]
  have hdiff : C*((1-s*t)/D) - C*((1-s*(-1))/(1+s^2-2*s*(-1))) =
      ((1+t)*s)*(C*(1-s)/((1+s)*D)) := by
    rw [show 1+s^2-2*s*(-1 : ℝ) = (1+s)^2 by ring]
    generalize hD' : D = d
    have hd' : d ≠ 0 := by rw [← hD']; exact hd.ne'
    field_simp [hd', show 1+s ≠ 0 by positivity]
    rw [← hD']
    dsimp [D]
    ring
  have hlow : 1/20 ≤ C*(1-s)/((1+s)*D) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hprod : (1+s)*D ≤ (11/8 : ℝ)^3 := by
      calc
        _ ≤ (1+s)*(1+s)^2 := mul_le_mul_of_nonneg_left hD (by positivity)
        _ = (1+s)^3 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) 3
    have hnum : (1/4 : ℝ)*(5/8) ≤ C*(1-s) :=
      mul_le_mul hC (by linarith) (by norm_num) (by linarith)
    linarith only [hnum, hprod]
  change (1+t)*s/20 ≤ _
  rw [hdiff]
  simpa only [div_eq_mul_inv, one_mul] using
    mul_le_mul_of_nonneg_left hlow (mul_nonneg ht hs)

private theorem cosine_deficit_bound {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hr₂ : r^2 ≤ 1/2) (δ : ℕ → ℝ)
    (hδ : ∀ n, 0 ≤ δ n ∧ δ n ≤ r^(5*(n+1))/16) (x : ℝ) :
    let e := fun n : ℕ => δ n *
      (Real.cos (((n+1 : ℕ) : ℝ)*(x+π)) - Real.cos (((n+1 : ℕ) : ℝ)*π))
    Summable e ∧ (∑' n, e n) ≤ (1-Real.cos x)*r^3/23 := by
  let e (n : ℕ) := δ n *
    (Real.cos (((n+1 : ℕ) : ℝ)*(x+π)) - Real.cos (((n+1 : ℕ) : ℝ)*π))
  let a := 1-Real.cos x
  have ha : 0 ≤ a := sub_nonneg.mpr (Real.cos_le_one x)
  have hgeom : Summable (fun n : ℕ => r^(5*(n+1))/8) := by
    have ht : r^5 < 1 := pow_lt_one₀ hr₀ hr₁ (by decide)
    have h := ((summable_geometric_of_lt_one (pow_nonneg hr₀ 5) ht).mul_left (r^5)).div_const 8
    refine h.congr ?_
    intro n
    calc
      _ = (r^5)^(n+1)/8 := by rw [pow_succ' (r^5) n]
      _ = _ := by rw [← pow_mul]
  have he : Summable e := by
    apply hgeom.of_norm_bounded
    intro n
    dsimp only [e]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hδ n).1]
    have h := (abs_sub _ _).trans (add_le_add
      (Real.abs_cos_le_one (((n+1 : ℕ) : ℝ)*(x+π)))
      (Real.abs_cos_le_one (((n+1 : ℕ) : ℝ)*π)))
    nlinarith only [mul_le_mul_of_nonneg_left h (hδ n).1, (hδ n).2]
  have hEven : Summable (fun n : ℕ => e (2*n)) := he.comp_injective (by
    intro i j h
    change 2*i = 2*j at h
    omega)
  have hOdd : Summable (fun n : ℕ => e (2*n+1)) := he.comp_injective (by
    intro i j h
    change 2*i+1 = 2*j+1 at h
    omega)
  have heq (n : ℕ) : e n = δ n*((-1 : ℝ)^(n+1)*
      (Real.cos (((n+1 : ℕ) : ℝ)*x)-1)) := by
    dsimp only [e]
    rw [mul_add, Real.cos_add_nat_mul_pi, Real.cos_nat_mul_pi]
    ring
  have hod (j : ℕ) : e (2*j+1) ≤ 0 := by
    rw [heq, show 2*j+1+1 = 2*(j+1) by omega, pow_mul]
    norm_num
    exact mul_nonpos_of_nonneg_of_nonpos (hδ _).1 (sub_nonpos.mpr (Real.cos_le_one _))
  have h9 (j : ℕ) : (2*(j : ℝ)+1)^2 ≤ 9^j := by
    have h : (2*(j : ℝ)+1) ≤ 3^j := by
      induction j with
      | zero => norm_num
      | succ n ih =>
        push_cast
        rw [pow_succ]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc
      _ ≤ (3^j : ℝ)^2 := pow_le_pow_left₀ (by positivity) h 2
      _ = (3^2 : ℝ)^j := by rw [← pow_mul, ← pow_mul, Nat.mul_comm j 2]
      _ = _ := by norm_num
  have h10 : r^10 ≤ 1/32 := by
    have h := pow_le_pow_left₀ (pow_nonneg hr₀ 2) hr₂ 5
    norm_num [← pow_mul] at h
    exact h
  let major (j : ℕ) := (a*r^5/16)*(9*r^10)^j
  have ht : 9*r^10 < 1 := by linarith
  have hsumMajor := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ 9*r^10) ht).mul_left
    (a*r^5/16)
  have hE (j : ℕ) : e (2*j) ≤ major j := by
    have he' : e (2*j) = δ (2*j)*(1-Real.cos (((2*j+1 : ℕ) : ℝ)*x)) := by
      rw [heq, pow_succ, pow_mul]
      norm_num
    rw [he']
    have hcos := one_sub_cos_nat_mul_le (2*j+1) x
    calc
      _ ≤ δ (2*j) * (((2*j+1 : ℕ) : ℝ)^2*a) :=
        mul_le_mul_of_nonneg_left hcos (hδ _).1
      _ ≤ (r^(5*(2*j+1))/16) * (9^j*a) := by
        apply mul_le_mul (hδ _).2 _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (by push_cast; exact h9 j) ha
      _ = major j := by
        rw [show 5*(2*j+1) = 5+10*j by omega, pow_add, pow_mul]
        dsimp [major]
        rw [mul_pow]
        ring
  refine ⟨he, ?_⟩
  rw [← tsum_even_add_odd hEven hOdd]
  have h₀ := hEven.tsum_le_tsum hE hsumMajor.summable
  have h₁ : (∑' j : ℕ, e (2*j+1)) ≤ 0 := tsum_nonpos hod
  have hsMajor : HasSum major ((a*r^5/16)*(1-9*r^10)⁻¹) := hsumMajor
  rw [hsMajor.tsum_eq] at h₀
  have h₂ : (a*r^5/16)*(1-9*r^10)⁻¹ ≤ a*r^3/23 := by
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (sub_pos.mpr ht)).2
    have hden : (23/32 : ℝ) ≤ 1-9*r^10 := by linarith
    have hpow : r^5 ≤ r^3/2 := by
      calc
        r^5 = r^3*r^2 := by ring
        _ ≤ r^3*(1/2) := mul_le_mul_of_nonneg_left hr₂ (by positivity)
        _ = _ := by ring
    nlinarith only [mul_le_mul_of_nonneg_left hpow ha,
      mul_le_mul_of_nonneg_left hden (show 0 ≤ a*r^3 by positivity)]
  linarith only [h₀, h₁, h₂]

private theorem power_symbol_gap_all_bases (p : ℕ) (hp : 2 ≤ p) (θ : ℝ) :
    let r : ℝ := (Real.sqrt (p : ℝ))⁻¹
    (1 + Real.cos θ)*r^3*(1/20 - 1/23) ≤ symbol p θ - symbol p π := by
  let r : ℝ := (Real.sqrt (p : ℝ))⁻¹
  let L : ℝ := Real.log p
  let T := 1 - eulerMascheroniConstant + Real.log (2*π)
  let C := π^2/36
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp₀ : (0 : ℝ) < p := by linarith
  have hroot := Real.sqrt_pos.mpr hp₀
  have hr₀ : 0 < r := inv_pos.mpr hroot
  have hr₂eq : r^2 = (p : ℝ)⁻¹ := by
    dsimp only [r]
    rw [inv_pow, Real.sq_sqrt hp₀.le]
  have hr₂ : r^2 ≤ 1/2 := by rw [hr₂eq, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) hp₂
  have hr₁ : r < 1 := by nlinarith [sq_nonneg (r-1)]
  have hr₃ : r^3 ≤ 3/8 := by
    have hh : r ≤ 3/4 := by nlinarith [sq_nonneg (r-3/4)]
    calc
      _ = r*r^2 := by ring
      _ ≤ (3/4)*(1/2) := mul_le_mul hh hr₂ (by positivity) (by norm_num)
      _ = _ := by norm_num
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hL' : L ≤ r⁻¹-r := by
    have hu := log_reciprocal_bound hr₀ hr₁.le
    have hlog : 2 * Real.log r = -L := by
      have h := Real.log_pow r 2
      rw [hr₂eq, Real.log_inv] at h
      simpa [L] using h.symm
    linarith
  have hT : 2 ≤ T := by
    have h₀ := Real.log_le_log (by norm_num : (0 : ℝ) < 2*3)
      (show 2*(3 : ℝ) ≤ 2*π by linarith [Real.pi_gt_three])
    rw [Real.log_mul (by norm_num) (by norm_num)] at h₀
    dsimp [T]
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, eulerMascheroniConstant_lt_two_thirds]
  have hscale (k : ℕ) : r^k * ((p : ℝ)^k) = Real.sqrt ((p : ℝ)^k) := by
    have hR : r * (p : ℝ) = Real.sqrt (p : ℝ) := by
      calc
        r*(p : ℝ) = r*(Real.sqrt (p : ℝ))^2 := by rw [Real.sq_sqrt hp₀.le]
        _ = _ := by dsimp [r]; field_simp [hroot.ne']
    rw [← mul_pow, hR]
    simp only [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul_natCast hp₀.le, ← Real.rpow_natCast_mul hp₀.le, mul_comm]
  let δ (n : ℕ) := r^(n+1)*(T+((n+1 : ℕ) : ℝ)*L) + C*r^(3*(n+1)) -
    2 * powerCoeff p (n+1)
  have hδ (n : ℕ) : 0 ≤ δ n ∧ δ n ≤ r^(5*(n+1))/16 := by
    let k := n+1
    have hq : 1 ≤ p^k := one_le_pow₀ (by omega : 1 ≤ p)
    have hb := Set.mem_Icc.mp (autocorrelation_integer_correction (p^k) hq)
    rw [Nat.cast_pow, Real.log_pow] at hb
    have hexpr : δ n = (2*r^k) * (π^2/(72*(p : ℝ)^k) -
      ((p : ℝ)^k * autocorrelation (((p : ℝ)^k)⁻¹) -
        (1 - eulerMascheroniConstant + log (2*π) + (k : ℝ)*log p)/2)) := by
      have hqR : (p : ℝ)^k ≠ 0 := pow_ne_zero _ hp₀.ne'
      have hs' : (1 / (p : ℝ)^k) = r^(2*k) := by
        rw [pow_mul, hr₂eq, inv_pow, one_div]
      change r^k*(T+(k : ℝ)*L)+C*r^(3*k)-2*powerCoeff p k = _
      unfold powerCoeff
      rw [← hscale, show π^2/(72*(p : ℝ)^k) = (π^2/72)*(1/(p : ℝ)^k) by field_simp, hs',
        show 3*k = k+2*k by omega, pow_add]
      dsimp [T, L, C]
      ring
    rw [hexpr]
    refine ⟨mul_nonneg (by positivity) hb.1, ?_⟩
    have hcalc : (2*r^k) * (1 / (24 * ((p : ℝ)^k)^3)) = r^(7*k)/12 := by
      rw [show (1 : ℝ)/(24*((p : ℝ)^k)^3) = (1/24) * (((p : ℝ)^k)⁻¹)^3 by
        field_simp, ← inv_pow, ← hr₂eq, ← pow_mul, ← pow_mul,
        show 7*k = k+(2*k)*3 by omega, pow_add]
      ring
    refine (mul_le_mul_of_nonneg_left hb.2 (by positivity : 0 ≤ 2*r^k)).trans ?_
    rw [hcalc, show 7*k = 5*k+2*k by omega, pow_add]
    have hsmall : r^(2*k) ≤ 1/2 := by
      exact (pow_le_pow_of_le_one hr₀.le hr₁.le (by dsimp [k]; omega)).trans hr₂
    calc
      _ ≤ r^(5*k)*(1/2)/12 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsmall (by positivity)) (by norm_num)
      _ ≤ _ := by nlinarith only [pow_nonneg hr₀.le (5*k)]
  let x := θ-π
  have hx₁ : x+π = θ := by dsimp [x]; ring
  have hx₂ : Real.cos x = -Real.cos θ := by simp [x, Real.cos_sub]
  have hδsum := cosine_deficit_bound hr₀.le hr₁ hr₂ δ hδ x
  dsimp only at hδsum
  rw [hx₁, hx₂] at hδsum
  let Δ (k : ℕ) := Real.cos ((k : ℝ)*θ)-Real.cos ((k : ℝ)*π)
  let main (k : ℕ) := r^k*(T+(k : ℝ)*L)*Δ k
  let corr (k : ℕ) := C*(r^3)^k*Δ k
  let err (k : ℕ) := δ k * Δ (k+1)
  let F (u : ℝ) := T*((1-r*u)/(1+r^2-2*r*u)) + L*(r*((1+r^2)*u-2*r)/(1+r^2-2*r*u)^2)
  let G (u : ℝ) := C*((1-r^3*u)/(1+(r^3)^2-2*r^3*u))
  have hm (θ' : ℝ) : HasSum (fun k : ℕ => r^k*(T+(k : ℝ)*L)*Real.cos ((k : ℝ)*θ'))
      (F (Real.cos θ')) := geometric_cosine_moments hr₀.le hr₁ T L θ'
  have hg (θ' : ℝ) : HasSum (fun k : ℕ => C*(r^3)^k*Real.cos ((k : ℝ)*θ')) (G (Real.cos θ')) := by
    have h := geometric_cosine_moments (pow_nonneg hr₀.le 3) (show r^3 < 1 by linarith)
      C 0 θ'
    dsimp only at h
    simp only [mul_zero, add_zero, zero_mul] at h
    change HasSum (fun k : ℕ => (r^3)^k*C*Real.cos ((k : ℝ)*θ')) (G (Real.cos θ')) at h
    refine h.congr_fun ?_
    intro k
    ring
  have hsm : HasSum main (F (Real.cos θ)-F (-1)) := by
    convert (hm θ).sub (hm π) using 1
    · ext k
      dsimp [main, Δ]
      ring
    · rw [Real.cos_pi]
  have hsg : HasSum corr (G (Real.cos θ)-G (-1)) := by
    convert (hg θ).sub (hg π) using 1
    · ext k
      dsimp [corr, Δ]
      ring
    · rw [Real.cos_pi]
  have hmShift : HasSum (fun n : ℕ => main (n+1)) (F (Real.cos θ)-F (-1)) := by
    apply (hasSum_nat_add_iff 1).mpr
    simpa [main, Δ] using hsm
  have hgShift : HasSum (fun n : ℕ => corr (n+1)) (G (Real.cos θ)-G (-1)) := by
    apply (hasSum_nat_add_iff 1).mpr
    simpa [corr, Δ] using hsg
  have hδsum' : Summable err ∧ (∑' n, err n) ≤ (1+Real.cos θ)*r^3/23 := by
    simpa only [sub_neg_eq_add] using hδsum
  have hcol : HasSum (fun n : ℕ => 2 * powerCoeff p (n+1)*Δ (n+1))
      ((F (Real.cos θ)-F (-1)) + (G (Real.cos θ)-G (-1)) - ∑' n, err n) := by
    refine ((hmShift.add hgShift).sub hδsum'.1.hasSum).congr_fun ?_
    intro n
    simp only [main, corr, err, δ, ← pow_mul]
    ring
  have hraw (θ' : ℝ) := ((power_synthesis_sharp p hp).1 θ').of_norm
  have hraw' (θ' : ℝ) : Summable (fun n : ℕ =>
      powerCoeff p (n+1)*Real.cos (((n+1 : ℕ) : ℝ)*θ')) := hraw θ'
  have hsym : symbol p θ - symbol p π = ∑' n, 2 * powerCoeff p (n+1)*Δ (n+1) := by
    unfold symbol
    simp only [Δ, mul_sub, mul_assoc]
    rw [( (hraw' θ).mul_left 2).tsum_sub ((hraw' π).mul_left 2), tsum_mul_left, tsum_mul_left]
    ring
  rw [hsym, hcol.tsum_eq]
  have hmain : 0 ≤ F (Real.cos θ)-F (-1) := cosine_moment_gap hr₀ hr₁ hT hL hL' θ
  have hcorr : (1+Real.cos θ)*r^3/20 ≤ G (Real.cos θ)-G (-1) :=
    geometric_correction_gap hr₀.le hr₃ θ
  change (1+Real.cos θ)*r^3*(1/20-1/23) ≤ _
  linarith only [hmain, hcorr, hδsum'.2]

/-- For every allowed integer base, the alternating phase is the unique minimizer and
its value is the sharp lower bound for the actual half-line synthesis. -/
theorem power_synthesis_sharp_at_pi_all_bases (p : ℕ) (hp : 2 ≤ p) :
    (∀ θ ∈ Icc (0 : ℝ) (2 * π), θ ≠ π → symbol p π < symbol p θ) ∧
    IsGreatest {m : ℝ | ∀ N (c : EuclideanSpace ℂ (Fin N)),
      SupportsPower p N c →
      m * (∑ i : Fin N, ‖c i‖ ^ 2 / ((i.val + 1 : ℕ) : ℝ)) ≤
        ‖D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance.synthesis N c‖ ^ 2}
      (symbol p π) := by
  have hstrict (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) (2*π)) (hne : θ ≠ π) :
      symbol p π < symbol p θ := by
    let x := θ-π
    have hc : Real.cos x = -Real.cos θ := by simp [x, Real.cos_sub]
    have hx : -(2*π) < x ∧ x < 2*π := by
      dsimp [x]
      constructor <;> linarith [hθ.1, hθ.2, Real.pi_pos]
    have ht : 0 < 1+Real.cos θ := by
      have hc' : Real.cos x < 1 := lt_of_le_of_ne (Real.cos_le_one _)
        (fun h => hne (sub_eq_zero.mp ((Real.cos_eq_one_iff_of_lt_of_lt hx.1 hx.2).mp h)))
      linarith
    have hp₀ : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have h := power_symbol_gap_all_bases p hp θ
    dsimp only at h
    have hb : 0 < (1+Real.cos θ)*((Real.sqrt (p : ℝ))⁻¹)^3*(1/20-1/23) :=
      mul_pos (mul_pos ht (by positivity)) (by norm_num)
    linarith only [h, hb]
  have hπ : π ∈ Icc (0 : ℝ) (2*π) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  obtain ⟨θ, hθ, hmin, hgreat⟩ := (power_synthesis_sharp p hp).2.2
  have heq : θ = π := by
    by_contra hne
    exact (not_lt_of_ge (hmin hπ)) (hstrict θ hθ hne)
  exact ⟨hstrict, heq ▸ hgreat⟩

#print axioms power_synthesis_sharp_at_pi_all_bases

end D5.S3.Observer.Hilbert.NymanAllBasePhase
