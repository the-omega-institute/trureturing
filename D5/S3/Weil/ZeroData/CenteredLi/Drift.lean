/- GID: D5/S3/Weil/ZeroData/CenteredLi/Drift
   generality: I
   mirror-B: D5/B/S3/Weil/ZeroData/CenteredLi/Drift
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite trigonometric integrals evaluate the full smooth contribution in harmonic numbers. -/

import D5.S3.Weil.ZeroData.CenteredLi.Core
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import D5.S3.Weil.ZeroData.CenteredLi.Density
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic

noncomputable section

namespace D5.S3.Weil.ZeroData.CenteredLi

open Real Filter MeasureTheory Set
open scoped BigOperators Topology

def angularLogCot (x : ℝ) : ℝ :=
  Real.log (Real.cos (x / 2)) - Real.log (Real.sin (x / 2))

def sineQuotient (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k,
    Real.cos (((2 * (j : ℤ) + 1 - (k : ℤ) : ℤ) : ℝ) * x)

def angularDirichlet (n : ℕ) (x : ℝ) : ℝ :=
  1 + 2 * ∑ k ∈ Finset.range n, Real.cos (((k + 1 : ℕ) : ℝ) * x)

lemma sin_mul_sineQuotient (k : ℕ) (x : ℝ) :
    Real.sin x * sineQuotient k x = Real.sin ((k : ℝ) * x) := by
  by_cases hk : k = 0
  · simp [hk, sineQuotient]
  have h := Real.sin_mul_sum_cos k (2 * x) ((1 - (k : ℝ)) * x)
  have hsum : (∑ j ∈ Finset.range k,
      Real.cos ((2 * x) * (j : ℝ) + (1 - (k : ℝ)) * x)) = sineQuotient k x := by
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    push_cast
    ring
  rw [hsum] at h
  convert h using 1 <;> ring_nf <;> simp

lemma continuous_sineQuotient (k : ℕ) : Continuous (sineQuotient k) := by
  unfold sineQuotient
  fun_prop

lemma integral_cos_integer (m : ℤ) :
    (∫ x in (0 : ℝ)..Real.pi, Real.cos ((m : ℝ) * x)) =
      if m = 0 then Real.pi else 0 := by
  by_cases hm : m = 0
  · simp [hm]
  · have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    rw [intervalIntegral.integral_comp_mul_left Real.cos hm', integral_cos]
    simp [hm, Real.sin_int_mul_pi]

lemma integral_sineQuotient (k : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, sineQuotient k x) =
      if Odd k then Real.pi else 0 := by
  classical
  unfold sineQuotient
  have hint (j : ℕ) : IntervalIntegrable
      (fun x : ℝ => Real.cos (((2 * (j : ℤ) + 1 - (k : ℤ) : ℤ) : ℝ) * x))
      volume 0 Real.pi := by
    have hc : Continuous
        (fun x : ℝ => Real.cos (((2 * (j : ℤ) + 1 - (k : ℤ) : ℤ) : ℝ) * x)) := by
      fun_prop
    exact hc.intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum (fun j _ => hint j)]
  simp_rw [integral_cos_integer]
  by_cases hk : Odd k
  · obtain ⟨m, hm⟩ := hk
    have hmk : m ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single m]
    · have hz : 2 * (m : ℤ) + 1 - (k : ℤ) = 0 := by omega
      simp [hz, show Odd k from ⟨m, hm⟩]
    · intro j _ hjm
      have hz : 2 * (j : ℤ) + 1 - (k : ℤ) ≠ 0 := by omega
      simp [hz]
    · intro hnot
      exact False.elim (hnot hmk)
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro j _
    have hz : 2 * (j : ℤ) + 1 - (k : ℤ) ≠ 0 := by
      intro hz
      apply hk
      exact ⟨j, by omega⟩
    simp [hz]

lemma angularLogCot_intervalIntegrable (a b : ℝ) :
    IntervalIntegrable angularLogCot volume a b := by
  have hc := (intervalIntegrable_log_cos (a := a / 2) (b := b / 2)).comp_mul_right
    (c := (1 / 2 : ℝ))
  have hs := (intervalIntegrable_log_sin (a := a / 2) (b := b / 2)).comp_mul_right
    (c := (1 / 2 : ℝ))
  have ha : a / 2 / (1 / 2 : ℝ) = a := by ring
  have hb : b / 2 / (1 / 2 : ℝ) = b := by ring
  rw [ha, hb] at hc hs
  change IntervalIntegrable
    (fun x : ℝ => Real.log (Real.cos (x / 2)) - Real.log (Real.sin (x / 2))) volume a b
  simpa only [Function.comp_apply, div_eq_mul_inv, one_mul] using hc.sub hs

lemma angularLogCot_hasDerivAt {x : ℝ} (hx : x ∈ Ioo 0 Real.pi) :
    HasDerivAt angularLogCot (-1 / Real.sin x) x := by
  have hspos : 0 < Real.sin (x / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos])
  have hcpos : 0 < Real.cos (x / 2) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [hx.1, hx.2, Real.pi_pos]
  have hhalf : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x := by
    simpa using (hasDerivAt_id x).div_const 2
  have hcos : HasDerivAt (fun y : ℝ => Real.cos (y / 2))
      (-Real.sin (x / 2) * (1 / 2)) x := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_cos (x / 2)).comp x hhalf
  have hsin : HasDerivAt (fun y : ℝ => Real.sin (y / 2))
      (Real.cos (x / 2) * (1 / 2)) x := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_sin (x / 2)).comp x hhalf
  have hc := hcos.log hcpos.ne'
  have hs := hsin.log hspos.ne'
  have hsin2 : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
    have htwo : 2 * (x / 2) = x := by ring
    simpa only [htwo] using Real.sin_two_mul (x / 2)
  convert hc.sub hs using 1
  · funext y
    rfl
  · rw [hsin2]
    field_simp [hspos.ne', hcpos.ne']
    nlinarith [Real.sin_sq_add_cos_sq (x / 2)]

lemma continuous_sin_mul_angularLogCot :
    Continuous (fun x : ℝ => Real.sin x * angularLogCot x) := by
  have hs : Continuous (fun x : ℝ => Real.sin (x / 2)) := by fun_prop
  have hc : Continuous (fun x : ℝ => Real.cos (x / 2)) := by fun_prop
  have h : Continuous (fun x : ℝ =>
      2 * Real.sin (x / 2) * (Real.cos (x / 2) * Real.log (Real.cos (x / 2))) -
        2 * Real.cos (x / 2) * (Real.sin (x / 2) * Real.log (Real.sin (x / 2)))) :=
    ((continuous_const.mul hs).mul (Real.continuous_mul_log.comp hc)).sub
      ((continuous_const.mul hc).mul (Real.continuous_mul_log.comp hs))
  convert h using 1
  funext x
  dsimp [angularLogCot]
  have hsin2 : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
    have htwo : 2 * (x / 2) = x := by ring
    simpa only [htwo] using Real.sin_two_mul (x / 2)
  rw [hsin2]
  ring

lemma continuous_sin_nat_mul_angularLogCot (k : ℕ) :
    Continuous (fun x : ℝ => Real.sin ((k : ℝ) * x) * angularLogCot x) := by
  have heq : (fun x : ℝ => Real.sin ((k : ℝ) * x) * angularLogCot x) =
      fun x => sineQuotient k x * (Real.sin x * angularLogCot x) := by
    funext x
    rw [← sin_mul_sineQuotient k x]
    ring
  rw [heq]
  exact (continuous_sineQuotient k).mul continuous_sin_mul_angularLogCot

lemma integral_angularLogCot :
    (∫ x in (0 : ℝ)..Real.pi, angularLogCot x) = 0 := by
  have hreflect (x : ℝ) : angularLogCot (Real.pi - x) = -angularLogCot x := by
    unfold angularLogCot
    rw [show (Real.pi - x) / 2 = Real.pi / 2 - x / 2 by ring,
      Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    ring
  have h := intervalIntegral.integral_comp_sub_left angularLogCot Real.pi
    (a := (0 : ℝ)) (b := Real.pi)
  simp only [hreflect, intervalIntegral.integral_neg, sub_self, sub_zero] at h
  linarith

lemma integral_angularLogCot_cos (k : ℕ) (hk : 0 < k) :
    (∫ x in (0 : ℝ)..Real.pi, angularLogCot x * Real.cos ((k : ℝ) * x)) =
      if Odd k then Real.pi / k else 0 := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hf := angularLogCot_intervalIntegrable 0 Real.pi
  have hcos : Continuous (fun x : ℝ => Real.cos ((k : ℝ) * x)) := by fun_prop
  have hprod := hf.mul_continuousOn hcos.continuousOn
  have hsum : IntervalIntegrable (sineQuotient k) volume 0 Real.pi :=
    (continuous_sineQuotient k).intervalIntegrable 0 Real.pi
  have hderiv (x : ℝ) (hx : x ∈ Ioo 0 Real.pi) :
      HasDerivAt (fun y : ℝ => Real.sin ((k : ℝ) * y) * angularLogCot y)
        ((k : ℝ) * (angularLogCot x * Real.cos ((k : ℝ) * x)) - sineQuotient k x) x := by
    have hs : HasDerivAt (fun y : ℝ => Real.sin ((k : ℝ) * y))
        (Real.cos ((k : ℝ) * x) * (k : ℝ)) x := by
      simpa only [Function.comp_def, mul_one] using
        (Real.hasDerivAt_sin ((k : ℝ) * x)).comp x
        ((hasDerivAt_id x).const_mul (k : ℝ))
    have hsin : Real.sin x ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
    have hratio : Real.sin ((k : ℝ) * x) / Real.sin x = sineQuotient k x := by
      apply (div_eq_iff hsin).mpr
      simpa only [mul_comm] using (sin_mul_sineQuotient k x).symm
    convert hs.mul (angularLogCot_hasDerivAt hx) using 1
    rw [show Real.sin ((k : ℝ) * x) * (-1 / Real.sin x) =
      -(Real.sin ((k : ℝ) * x) / Real.sin x) by ring, hratio]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le
    (continuous_sin_nat_mul_angularLogCot k).continuousOn hderiv
    ((hprod.const_mul (k : ℝ)).sub hsum)
  simp only [mul_zero, Real.sin_zero, Real.sin_nat_mul_pi, zero_mul, sub_self] at hFTC
  rw [intervalIntegral.integral_sub (hprod.const_mul (k : ℝ)) hsum,
    intervalIntegral.integral_const_mul, integral_sineQuotient] at hFTC
  by_cases hodd : Odd k
  · rw [if_pos hodd] at hFTC ⊢
    apply (eq_div_iff hk').mpr
    linarith
  · rw [if_neg hodd] at hFTC ⊢
    exact (mul_eq_zero.mp (by linarith : (k : ℝ) *
      (∫ x in (0 : ℝ)..Real.pi, angularLogCot x * Real.cos ((k : ℝ) * x)) = 0)).resolve_left hk'

lemma odd_reciprocal_sum (n : ℕ) :
    (∑ k ∈ Finset.range n, if Odd (k + 1) then (((k + 1 : ℕ) : ℝ))⁻¹ else 0) =
      (harmonic n : ℝ) - (harmonic (n / 2) : ℝ) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, harmonic_succ]
    push_cast
    by_cases hodd : Odd (n + 1)
    · have hdiv : (n + 1) / 2 = n / 2 := by
        obtain ⟨m, hm⟩ := hodd
        omega
      rw [if_pos hodd, hdiv]
      ring
    · have heven := Nat.not_odd_iff_even.mp hodd
      have hdiv : (n + 1) / 2 = n / 2 + 1 := by
        obtain ⟨m, hm⟩ := heven
        omega
      have hden : (((n + 1 : ℕ) : ℝ)) = 2 * (((n / 2 + 1 : ℕ) : ℝ)) := by
        have hnat : n + 1 = 2 * (n / 2 + 1) := by
          obtain ⟨m, hm⟩ := heven
          omega
        exact_mod_cast hnat
      rw [if_neg hodd, hdiv, harmonic_succ]
      push_cast
      push_cast at hden
      rw [hden]
      simp only [mul_inv_rev]
      norm_num <;> ring

lemma continuous_angularDirichlet (n : ℕ) : Continuous (angularDirichlet n) := by
  unfold angularDirichlet
  fun_prop

lemma integral_angularDirichlet (n : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, angularDirichlet n x) = Real.pi := by
  have hsum : IntervalIntegrable
      (fun x : ℝ => ∑ k ∈ Finset.range n, Real.cos (((k + 1 : ℕ) : ℝ) * x))
      volume 0 Real.pi := by
    have hc : Continuous
        (fun x : ℝ => ∑ k ∈ Finset.range n, Real.cos (((k + 1 : ℕ) : ℝ) * x)) := by
      fun_prop
    exact hc.intervalIntegrable _ _
  have hterm (k : ℕ) : IntervalIntegrable
      (fun x : ℝ => Real.cos (((k + 1 : ℕ) : ℝ) * x)) volume 0 Real.pi :=
    (by fun_prop : Continuous
      (fun x : ℝ => Real.cos (((k + 1 : ℕ) : ℝ) * x))).intervalIntegrable _ _
  unfold angularDirichlet
  rw [intervalIntegral.integral_add intervalIntegrable_const (hsum.const_mul 2),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun k _ => hterm k)]
  have hzero (k : ℕ) : (∫ x in (0 : ℝ)..Real.pi,
      Real.cos (((k + 1 : ℕ) : ℝ) * x)) = 0 := by
    simpa [show (k : ℤ) + 1 ≠ 0 by omega] using integral_cos_integer (k + 1 : ℤ)
  simp only [hzero, Finset.sum_const_zero, mul_zero, add_zero,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

lemma integral_angularDirichlet_mul_logCot (n : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, angularDirichlet n x * angularLogCot x) =
      2 * Real.pi * ((harmonic n : ℝ) - (harmonic (n / 2) : ℝ) / 2) := by
  have hf := angularLogCot_intervalIntegrable 0 Real.pi
  have hterm (k : ℕ) : IntervalIntegrable
      (fun x : ℝ => angularLogCot x * Real.cos (((k + 1 : ℕ) : ℝ) * x)) volume 0 Real.pi :=
    hf.mul_continuousOn (by fun_prop : Continuous
      (fun x : ℝ => Real.cos (((k + 1 : ℕ) : ℝ) * x))).continuousOn
  have heq : (fun x : ℝ => angularDirichlet n x * angularLogCot x) =
      fun x => angularLogCot x + 2 *
        ∑ k ∈ Finset.range n, angularLogCot x * Real.cos (((k + 1 : ℕ) : ℝ) * x) := by
    funext x
    calc
      _ = angularLogCot x + 2 *
          ((∑ k ∈ Finset.range n, Real.cos (((k + 1 : ℕ) : ℝ) * x)) *
            angularLogCot x) := by
        unfold angularDirichlet
        ring
      _ = _ := by
        rw [Finset.sum_mul]
        congr 2
        apply Finset.sum_congr rfl
        intro k _
        ring
  have hsumint : IntervalIntegrable
      (fun x : ℝ => ∑ k ∈ Finset.range n,
        angularLogCot x * Real.cos (((k + 1 : ℕ) : ℝ) * x)) volume 0 Real.pi := by
    simpa only [Finset.sum_fn] using
      IntervalIntegrable.sum (Finset.range n) (fun k _ => hterm k)
  rw [heq, intervalIntegral.integral_add hf (hsumint.const_mul 2),
    integral_angularLogCot, zero_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun k _ => hterm k)]
  simp_rw [integral_angularLogCot_cos _ (Nat.succ_pos _)]
  have hsum : (∑ k ∈ Finset.range n,
      if Odd (k + 1) then Real.pi / (((k + 1 : ℕ) : ℝ)) else 0) =
      Real.pi * ((harmonic n : ℝ) - (harmonic (n / 2) : ℝ) / 2) := by
    rw [← odd_reciprocal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hodd : Odd (k + 1) <;> simp [hodd, div_eq_mul_inv]
  rw [hsum]
  ring

lemma angular_smooth_drift (n : ℕ) :
    (1 / (2 * Real.pi)) * (∫ x in (0 : ℝ)..Real.pi,
      angularDirichlet n x * (angularLogCot x - Real.log (4 * Real.pi))) =
      (harmonic n : ℝ) - (harmonic (n / 2) : ℝ) / 2 - Real.log (4 * Real.pi) / 2 := by
  have hf : IntervalIntegrable
      (fun x : ℝ => angularDirichlet n x * angularLogCot x) volume 0 Real.pi := by
    simpa only [mul_comm] using (angularLogCot_intervalIntegrable 0 Real.pi).mul_continuousOn
      (continuous_angularDirichlet n).continuousOn
  have hc : IntervalIntegrable
      (fun x : ℝ => angularDirichlet n x * Real.log (4 * Real.pi)) volume 0 Real.pi :=
    (continuous_angularDirichlet n).intervalIntegrable _ _ |>.mul_const _
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub hf hc, intervalIntegral.integral_mul_const,
    integral_angularDirichlet, integral_angularDirichlet_mul_logCot]
  field_simp <;> ring

lemma mainDensity_angleHeight {x : ℝ} (hx : x ∈ Ioo 0 Real.pi) :
    mainDensity (angleHeight x) =
      (angularLogCot x - Real.log (4 * Real.pi)) / (2 * Real.pi) := by
  have hs : 0 < Real.sin (x / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos])
  have hc : 0 < Real.cos (x / 2) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [hx.1, hx.2, Real.pi_pos]
  have hheight : angleHeight x = Real.cos (x / 2) / (2 * Real.sin (x / 2)) := by
    simp only [angleHeight, Real.tan_eq_sin_div_cos]
    field_simp [hs.ne', hc.ne'] <;> ring
  have hfrac : angleHeight x / (2 * Real.pi) =
      Real.cos (x / 2) / (Real.sin (x / 2) * (4 * Real.pi)) := by
    rw [hheight]
    field_simp [hs.ne', Real.pi_ne_zero]
    ring
  rw [mainDensity, hfrac, Real.log_div hc.ne' (mul_ne_zero hs.ne' (by positivity)),
    Real.log_mul hs.ne' (by positivity : 4 * Real.pi ≠ 0)]
  dsimp [angularLogCot]
  ring

lemma mainDensity_theta {t : ℝ} (ht : 0 < t) :
    mainDensity t = (angularLogCot (theta t) - Real.log (4 * Real.pi)) / (2 * Real.pi) := by
  simpa only [angleHeight_theta ht] using
    mainDensity_angleHeight ⟨theta_pos t, theta_lt_pi ht⟩

lemma theta_image_positive : theta '' Ioi (0 : ℝ) = Ioo 0 Real.pi := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨theta_pos t, theta_lt_pi ht⟩
  · intro hx
    exact ⟨angleHeight x, angleHeight_pos hx, theta_angleHeight hx⟩

def angularSmooth (n : ℕ) (x : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    (angularDirichlet n x * (angularLogCot x - Real.log (4 * Real.pi)))

lemma angularSmooth_intervalIntegrable (n : ℕ) :
    IntervalIntegrable (angularSmooth n) volume 0 Real.pi := by
  change IntervalIntegrable (fun x : ℝ => (1 / (2 * Real.pi)) *
    (angularDirichlet n x * (angularLogCot x - Real.log (4 * Real.pi)))) volume 0 Real.pi
  exact (((angularLogCot_intervalIntegrable 0 Real.pi).sub intervalIntegrable_const).continuousOn_mul
    (continuous_angularDirichlet n).continuousOn).const_mul _

lemma angularSmooth_pullback (n : ℕ) {t : ℝ} (ht : 0 < t) :
    |-1 / cayleyDenom t| • angularSmooth n (theta t) = kernel n t * mainDensity t := by
  have hdir : angularDirichlet n (theta t) = cayleyDenom t * kernel n t :=
    (cayleyDenom_mul_kernel n t).symm
  rw [abs_div, abs_neg, abs_one, abs_of_pos (cayleyDenom_pos t), smul_eq_mul,
    angularSmooth, hdir, mainDensity_theta ht]
  field_simp [(cayleyDenom_pos t).ne'] <;> ring

lemma smooth_full_integrable (n : ℕ) :
    IntegrableOn (fun t => kernel n t * mainDensity t) (Ioi (0 : ℝ)) := by
  have hang : IntegrableOn (angularSmooth n) (Ioo 0 Real.pi) :=
    (angularSmooth_intervalIntegrable n).1.mono_set Ioo_subset_Ioc_self
  have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun t (_ : t ∈ Ioi (0 : ℝ)) => (hasDerivAt_theta t).hasDerivWithinAt)
    theta_strictAnti.injective.injOn (angularSmooth n)
  rw [theta_image_positive] at hiff
  apply (hiff.mp hang).congr
  exact ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => angularSmooth_pullback n ht)

lemma integral_smooth_full (n : ℕ) :
    (∫ t in Ioi (0 : ℝ), kernel n t * mainDensity t) =
      (harmonic n : ℝ) - (harmonic (n / 2) : ℝ) / 2 - Real.log (4 * Real.pi) / 2 := by
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t (_ : t ∈ Ioi (0 : ℝ)) => (hasDerivAt_theta t).hasDerivWithinAt)
    theta_strictAnti.injective.injOn (angularSmooth n)
  rw [theta_image_positive] at hsub
  have hpull : (∫ t in Ioi (0 : ℝ),
      |-1 / cayleyDenom t| • angularSmooth n (theta t)) =
        ∫ t in Ioi (0 : ℝ), kernel n t * mainDensity t := by
    exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => angularSmooth_pullback n ht)
  rw [hpull] at hsub
  rw [← hsub, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
  unfold angularSmooth
  rw [intervalIntegral.integral_const_mul]
  exact angular_smooth_drift n

lemma smoothHead_tendsto (n : ℕ) :
    Tendsto (fun V : ℝ => smoothHead V n) atTop
      (𝓝 ((harmonic n : ℝ) - (harmonic (n / 2) : ℝ) / 2 -
        Real.log (4 * Real.pi) / 2)) := by
  simpa only [smoothHead, integral_smooth_full, id_eq] using
    (intervalIntegral_tendsto_integral_Ioi 0 (smooth_full_integrable n) tendsto_id)

end D5.S3.Weil.ZeroData.CenteredLi
