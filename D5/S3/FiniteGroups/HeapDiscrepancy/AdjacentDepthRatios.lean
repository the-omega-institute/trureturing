/- GID: D5/S3/FiniteGroups/HeapDiscrepancy/AdjacentDepthRatios
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/HeapDiscrepancy/AdjacentDepthRatios
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Recover the depth and remaining exponent from two adjacent partner ratios. -/

import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace D5.S3.FiniteGroups.HeapDiscrepancy.AdjacentDepthRatios

/-- Consecutive one-partner numerators, after dividing by the common factor at depth t. -/
def onePartner (p t n : ℕ) : ℚ :=
  let q : ℚ := p
  let b := q + (q - 1) * t
  (q ^ n * (b + q) - q) / (q ^ n * (b + 1) - 1)

/-- Consecutive two-partner numerators at depths t and t+1, with n=k-t. -/
def twoPartner (p t n : ℕ) : ℚ :=
  let q : ℚ := p
  let c := (q + 1) * q ^ t
  (c * q * (q + (q - 1) * ((n : ℚ) - 1)) - q) /
    (c * (q + (q - 1) * n) - q)

private def weight (p t : ℕ) : ℕ := p + (p - 1) * t

private theorem power_bound {p : ℕ} (hp : 2 ≤ p) (t : ℕ) :
    1 + (p - 1) * t ≤ p ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hone : 1 ≤ p ^ t := Nat.one_le_pow _ _ (by omega)
    have h := Nat.mul_le_mul_left (p - 1) hone
    have he : p - 1 + 1 = p := by omega
    rw [pow_succ, Nat.mul_succ]
    nlinarith

private theorem normalize_first {p t n : ℕ} (hp : 2 ≤ p) (hn : 0 < n) :
    ((p : ℚ) - 1) / (onePartner p t n - 1) - 1 =
      (weight p t : ℚ) * (p : ℚ) ^ n / ((p : ℚ) ^ n - 1) := by
  have hp' : (1:ℚ) < p := by exact_mod_cast (show 1 < p by omega)
  have hv : (1:ℚ) < (p:ℚ)^n := one_lt_pow₀ hp' hn.ne'
  have hcast : ((p - 1 : ℕ) : ℚ) = (p:ℚ)-1 := Nat.cast_sub (by omega)
  unfold onePartner weight
  push_cast
  rw [hcast]
  have hb : 0 ≤ ((p:ℚ) - 1) * t := by positivity
  have hd : 0 < (p:ℚ)^n * (((p:ℚ) + (p-1:ℚ)*t)+1)-1 := by nlinarith
  have hdelta : (p:ℚ)^n * (((p:ℚ) + (p-1:ℚ)*t)+p)-p -
      ((p:ℚ)^n * (((p:ℚ) + (p-1:ℚ)*t)+1)-1) ≠ 0 := by nlinarith [mul_pos (sub_pos.mpr hp') (sub_pos.mpr hv)]
  rw [div_sub_one hd.ne']
  field_simp [hdelta, hd.ne', (sub_pos.mpr hv).ne']
  ring

private theorem normalize_second {p t n : ℕ} (hp : 2 ≤ p) (hn : 0 < n) :
    ((p:ℚ) - 1)^2 / (twoPartner p t n - 1) - ((p:ℚ)-1) =
      (p:ℚ) * (((p:ℚ)+1)*(p:ℚ)^t - 1) / ((((p:ℚ)+1)*(p:ℚ)^t)*n) := by
  have hp' : (1:ℚ) < p := by exact_mod_cast (show 1 < p by omega)
  have hn' : (0:ℚ) < n := by exact_mod_cast hn
  have hw : (1:ℚ) ≤ (p:ℚ)^t := one_le_pow₀ hp'.le
  let c : ℚ := ((p:ℚ)+1) * (p:ℚ)^t
  have hc : 1 < c := by dsimp [c]; nlinarith
  have hd : 0 < c * ((p:ℚ) + (p-1:ℚ)*n)-p := by
    nlinarith [mul_pos (sub_pos.mpr hc) (show (0:ℚ)<p by positivity),
      mul_nonneg (show 0 ≤ c by linarith) (mul_nonneg (sub_nonneg.mpr hp'.le) hn'.le)]
  have he : c*(p:ℚ)*((p:ℚ)+(p-1:ℚ)*((n:ℚ)-1))-p -
      (c*((p:ℚ)+(p-1:ℚ)*n)-p) = c*((p:ℚ)-1)^2*n := by ring
  have hdif : 0 < c*((p:ℚ)-1)^2*n := by positivity
  change ((p:ℚ)-1)^2 / ((c*p*(p+(p-1:ℚ)*((n:ℚ)-1))-p) /
    (c*(p+(p-1:ℚ)*n)-p) - 1) - ((p:ℚ)-1) = p*(c-1)/(c*n)
  rw [div_sub_one hd.ne', he]
  field_simp [hd.ne', hdif.ne']
  ring

private theorem first_separation (a b v z : ℕ) (hv : 1 < v) (hz : 1 < z) (hb : 0 < b)
    (h : (a:ℚ) * (v * z) / (v*z-1:ℚ) = b*v/(v-1:ℚ)) : v - 1 < b := by
  have hv' : (1:ℚ) < v := by exact_mod_cast hv
  have hz' : (1:ℚ) < z := by exact_mod_cast hz
  have hb' : (0:ℚ) < b := by exact_mod_cast hb
  have hvz : (1:ℚ) < v*z := one_lt_mul_of_lt_of_le hv' hz'.le
  have hc := (div_eq_div_iff (sub_pos.mpr hvz).ne' (sub_pos.mpr hv').ne').mp h
  have ident : ((a:ℚ)-b)*z*(v-1:ℚ) = b*(z-1:ℚ) := by
    apply mul_left_cancel₀ (show (v:ℚ) ≠ 0 by positivity)
    linear_combination hc
  have hab : b < a := by
    by_contra! hle
    have hle' : (a:ℚ) ≤ b := by exact_mod_cast hle
    have bad := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle') (show (0:ℚ) ≤ z by positivity))
      (sub_nonneg.mpr hv'.le)
    linarith [mul_pos hb' (sub_pos.mpr hz')]
  have hgap : (1:ℚ) ≤ a-b := by exact_mod_cast (show (1:ℤ) ≤ (a:ℤ)-b by omega)
  have step := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hgap (show (0:ℚ) ≤ z by positivity)) (sub_nonneg.mpr hv'.le)
  have hvb : (v:ℚ)-1 < b := by
    by_contra! bad
    nlinarith [mul_nonneg (sub_nonneg.mpr bad) (show (0:ℚ) ≤ z by positivity)]
  have hvb' : (v:ℚ)<(b:ℚ)+1 := by linarith
  have : v < b+1 := by exact_mod_cast hvb'
  omega

private theorem second_separation (n r c e : ℕ) (hn : r < n) (hr : 0 < r)
    (hc : 1 < c) (he : 1 < e)
    (h : ((c:ℚ)-1)/(c*n) = ((e:ℚ)-1)/(e*r)) : e - 1 < r := by
  have hn' : (0:ℚ)<n := by exact_mod_cast (show 0<n by omega)
  have hr' : (0:ℚ)<r := by exact_mod_cast hr
  have hc' : (1:ℚ)<c := by exact_mod_cast hc
  have he' : (1:ℚ)<e := by exact_mod_cast he
  have eq := (div_eq_div_iff (by positivity) (by positivity)).mp h
  have diff : (n:ℚ) * (e-1:ℚ) < r*e := by
    by_contra! bad
    have := mul_le_mul_of_nonneg_left bad (show (0:ℚ) ≤ c by positivity)
    nlinarith [mul_pos hr' (show (0:ℚ)<e by positivity)]
  have gap : (r:ℚ) + 1 ≤ n := by exact_mod_cast (show r+1 ≤ n by omega)
  have := mul_le_mul_of_nonneg_right gap (sub_nonneg.mpr he'.le)
  have bound : (e:ℚ)<r+1 := by linarith
  have : e < r+1 := by exact_mod_cast bound
  omega

private theorem impossible {p t u n r : ℕ} (hp : 2 ≤ p) (hr : 0 < r) (hlt : r < n)
    (h₁ : onePartner p t n = onePartner p u r)
    (h₂ : twoPartner p t n = twoPartner p u r) : False := by
  have hn : 0 < n := by omega
  have hp' : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
  have hfirst := (normalize_first (t:=t) hp hn).symm.trans ((congrArg
    (fun x : ℚ => ((p:ℚ)-1)/(x-1)-1) h₁).trans (normalize_first hp hr))
  have hsec := (normalize_second (t:=t) hp hn).symm.trans ((congrArg
    (fun x : ℚ => ((p:ℚ)-1)^2/(x-1)-((p:ℚ)-1)) h₂).trans (normalize_second hp hr))
  have heq : n = r + (n-r) := by omega
  have hpr : 1 < p^r := one_lt_pow₀ (by omega) hr.ne'
  have hpd : 1 < p^(n-r) := one_lt_pow₀ (by omega) (by omega)
  have hb : 0 < weight p u := by unfold weight; omega
  have hbv := first_separation (weight p t) (weight p u) (p^r) (p^(n-r)) hpr hpd hb (by
    push_cast
    rw [heq, pow_add] at hfirst
    exact hfirst)
  have hc : 1 < (p+1)*p^t := by nlinarith [Nat.one_le_pow t p (by omega)]
  have he : 1 < (p+1)*p^u := by nlinarith [Nat.one_le_pow u p (by omega)]
  have hbr := second_separation n r ((p+1)*p^t) ((p+1)*p^u) hlt hr hc he (by
    push_cast
    apply mul_left_cancel₀ (show (p:ℚ) ≠ 0 by positivity)
    simpa only [mul_div_assoc] using hsec)
  have powr := power_bound hp r
  have powu := power_bound hp u
  have hu := Nat.mul_le_mul_left u (show 1 ≤ p-1 by omega)
  have hrr := Nat.mul_le_mul_left r (show 1 ≤ p-1 by omega)
  unfold weight at hbv
  nlinarith [Nat.sub_add_cancel (show 1 ≤ (p+1)*p^u by omega),
    Nat.sub_add_cancel (show 1 ≤ p^r by omega), Nat.one_le_pow u p (by omega)]

/-- At a fixed integer base, the two adjacent partner ratios determine the initial
depth and the remaining exponent, hence the original exponent. -/
theorem readings_injective (p : ℕ) (hp : 2 ≤ p) (t n u r : ℕ) (hn : 0 < n) (hr : 0 < r)
    (h₁ : onePartner p t n = onePartner p u r) (h₂ : twoPartner p t n = twoPartner p u r) :
    t = u ∧ n = r := by
  have eq : n = r := by
    rcases lt_trichotomy n r with h | e | h
    · exact (impossible hp hn h h₁.symm h₂.symm).elim
    · exact e
    · exact (impossible hp hr h h₁ h₂).elim
  subst r
  have first := (normalize_first (t:=t) hp hn).symm.trans ((congrArg
    (fun x : ℚ => ((p:ℚ)-1)/(x-1)-1) h₁).trans (normalize_first hp hn))
  have hp' : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
  have hv := one_lt_pow₀ hp' hn.ne'
  have cross := (div_left_inj' (sub_pos.mpr hv).ne').mp first
  have ww := mul_right_cancel₀ (show (p:ℚ)^n ≠ 0 by positivity) cross
  have weq : weight p t = weight p u := by exact_mod_cast ww
  unfold weight at weq
  exact ⟨Nat.eq_of_mul_eq_mul_left (by omega : 0 < p-1) (Nat.add_left_cancel weq), rfl⟩
end D5.S3.FiniteGroups.HeapDiscrepancy.AdjacentDepthRatios
