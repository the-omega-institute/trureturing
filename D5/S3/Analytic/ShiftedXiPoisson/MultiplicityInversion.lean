/- GID: D5/S3/Analytic/ShiftedXiPoisson/MultiplicityInversion
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/MultiplicityInversion
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus]
   utility: none
   digest: Recover the full multiplicity distribution from its continuously weighted Nyman coefficient curve. -/

import D5.S3.Analytic.ShiftedXiPoisson.MultiplicityAbelComposition
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp

/-!
The complete continuously weighted Nyman coefficient curve determines the
nonnegative Poisson weights grouped by positive analytic multiplicity, provided
their first moment is finite. The proof uses the frozen Abel composition,
continuity of the deficit profile, and a one-sided power-series tail estimate.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set MeasureTheory Filter
open scoped Topology
open D5.S3.Analytic.ShiftedXiPoisson.MultiplicityAbelComposition

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.MultiplicityInversion

private lemma profileTerm_bounds {w : ℝ} (hw : 0 ≤ w) (n : ℕ) {y : ℝ}
    (hy : y ∈ Icc 0 1) : 0 ≤ w * (1 - (1-y)^(n+1)) ∧
    w * (1 - (1-y)^(n+1)) ≤ y * ((n + 1 : ℝ) * w) := by
  have h := one_add_mul_sub_le_pow (a := 1 - y) (by linarith [hy.2] : -1 ≤ 1 - y) (n+1)
  push_cast at h
  constructor
  · exact mul_nonneg hw (sub_nonneg.mpr (pow_le_one₀ (by linarith [hy.2]) (by linarith [hy.1])))
  · calc
      _ ≤ w * ((n+1 : ℝ) * y) := mul_le_mul_of_nonneg_left (by linarith only [h]) hw
      _ = _ := by ring

private lemma profile_regular {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hs : Summable (fun n : ℕ => (n+1 : ℝ) * w n)) :
    ContinuousOn (multiplicityProfile w) (Icc 0 1) ∧
    ∀ z ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (fun y => multiplicityProfile w y * y ^ (-3 / 2 : ℝ)) volume 0 z := by
  refine ⟨?_, ?_⟩
  · unfold multiplicityProfile
    refine continuousOn_tsum (fun n => by fun_prop) hs (fun n y hy => ?_)
    obtain ⟨h₀, hb⟩ := profileTerm_bounds (hw n) n hy
    rw [Real.norm_eq_abs, abs_of_nonneg h₀]
    exact hb.trans (mul_le_of_le_one_left (mul_nonneg (by positivity) (hw n)) hy.2)
  · intro z hz
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hz.1]
    rcases eq_or_lt_of_le hz.1 with rfl | hz₀
    · simp
    let C : ℝ := ∑' n : ℕ, (n + 1 : ℝ) * w n
    have hpow : IntegrableOn (fun y : ℝ => y ^ (-1 / 2 : ℝ)) (Ioo 0 z) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff hz₀).2 (by norm_num)
    refine (hpow.const_mul C).mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      apply Measurable.mul _ (by fun_prop)
      unfold multiplicityProfile
      exact Measurable.tsum fun n => by fun_prop
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with y hy
      have hy' : y ∈ Icc 0 1 := ⟨hy.1.le, hy.2.le.trans hz.2⟩
      have h₀ (n : ℕ) := (profileTerm_bounds (hw n) n hy').1
      have hb (n : ℕ) := (profileTerm_bounds (hw n) n hy').2
      have hn : 0 ≤ multiplicityProfile w y := tsum_nonneg h₀
      have hC : multiplicityProfile w y ≤ y * C := by
        unfold multiplicityProfile C
        rw [← tsum_mul_left]
        exact (Summable.of_nonneg_of_le h₀ hb (hs.mul_left y)).tsum_le_tsum hb (hs.mul_left y)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn (Real.rpow_nonneg hy.1.le _))]
      calc
        _ ≤ (y * C) * y ^ (-3 / 2 : ℝ) := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hy.1.le _)
        _ = C * y ^ (-1 / 2 : ℝ) := by
          rw [mul_comm y C, mul_assoc]
          congr 1
          conv_lhs => arg 1; rw [← Real.rpow_one y]
          rw [← Real.rpow_add hy.1]
          norm_num

private theorem eqProfile_of_eqDeficits {w v : ℕ → ℝ}
    (hw : ∀ n, 0 ≤ w n) (hv : ∀ n, 0 ≤ v n)
    (hsw : Summable (fun n : ℕ => (n+1 : ℝ) * w n))
    (hsv : Summable (fun n : ℕ => (n+1 : ℝ) * v n))
    (heq : EqOn
      (fun r => ∫ u : ℝ, multiplicityProfile w (r / (1+u^2)))
      (fun r => ∫ u : ℝ, multiplicityProfile v (r / (1+u^2))) (Icc 0 1)) :
    EqOn (multiplicityProfile w) (multiplicityProfile v) (Ioo 0 1) := by
  obtain ⟨hcw, hiw⟩ := profile_regular hw hsw
  obtain ⟨hcv, hiv⟩ := profile_regular hv hsv
  let fw := fun y : ℝ => multiplicityProfile w y * y ^ (-3 / 2 : ℝ)
  let fv := fun y : ℝ => multiplicityProfile v y * y ^ (-3 / 2 : ℝ)
  have hint {z : ℝ} (hz : z ∈ Ioo 0 1) :
      (∫ y in 0..z, fw y) = ∫ y in 0..z, fv y := by
    have hwA := profile_integral_abel_composition w hw hsw hz.1 hz.2.le
    have hvA := profile_integral_abel_composition v hv hsv hz.1 hz.2.le
    have hh := setIntegral_congr_fun (μ := volume) measurableSet_Ioo
      (f := fun r => ((∫ u : ℝ, multiplicityProfile w (r / (1 + u ^ 2))) / r) /
        Real.sqrt (z - r))
      (g := fun r => ((∫ u : ℝ, multiplicityProfile v (r / (1 + u ^ 2))) / r) /
        Real.sqrt (z - r))
      (fun r hr => by
        have h := heq (show r ∈ Icc 0 1 from ⟨hr.1.le, hr.2.le.trans hz.2.le⟩)
        dsimp only at h ⊢
        rw [h])
    rw [hwA, hvA] at hh
    simp only [intervalIntegral.integral_of_le hz.1.le, integral_Ioc_eq_integral_Ioo]
    exact mul_left_cancel₀ Real.pi_ne_zero hh
  intro y hy
  have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  have hn : Icc (0 : ℝ) 1 ∈ 𝓝 y :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hy) Ioo_subset_Icc_self
  have hwp : ContinuousAt fw y :=
    ((hcw y hy').continuousAt hn).mul (continuousAt_id.rpow_const (Or.inl hy.1.ne'))
  have hvp : ContinuousAt fv y :=
    ((hcv y hy').continuousAt hn).mul (continuousAt_id.rpow_const (Or.inl hy.1.ne'))
  have hdw := intervalIntegral.integral_hasDerivAt_right (hiw y hy')
    (show StronglyMeasurableAtFilter fw (𝓝 y) volume from
      (by
        have hm : Measurable fw := Measurable.mul (Measurable.tsum fun _ => by fun_prop) (by fun_prop)
        exact hm.stronglyMeasurable.stronglyMeasurableAtFilter)) hwp
  have hdv := intervalIntegral.integral_hasDerivAt_right (hiv y hy')
    (show StronglyMeasurableAtFilter fv (𝓝 y) volume from
      (by
        have hm : Measurable fv := Measurable.mul (Measurable.tsum fun _ => by fun_prop) (by fun_prop)
        exact hm.stronglyMeasurable.stronglyMeasurableAtFilter)) hvp
  have hloc : (fun z => ∫ x in 0..z, fw x) =ᶠ[𝓝 y] (fun z => ∫ x in 0..z, fv x) :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hy) fun z hz => hint hz
  have he := (hdw.congr_of_eventuallyEq hloc.symm).unique hdv
  exact mul_right_cancel₀ (Real.rpow_pos_of_pos hy.1 _).ne' he


private theorem eventually_depth :
    ∀ᶠ q : ℝ in 𝓝[>] 0, q ∈ Ioo (0 : ℝ) 1 :=
  (mem_nhdsGT_iff_exists_Ioo_subset (a := (0 : ℝ))).2 ⟨1, by norm_num, Subset.rfl⟩

private theorem sum_powers_tail_at_zero (d : ℕ → ℝ) (hd : Summable d) (n : ℕ) :
    Tendsto (fun q : ℝ => ∑' j : ℕ, d (j + n) * q^j) (𝓝[>] 0) (𝓝 (d n)) := by
  let bound : ℝ := ∑' j : ℕ, |d (j+(n+1))|
  have hs : Summable (fun j : ℕ => d (j+n)) := (summable_nat_add_iff n).2 hd
  have hs' : Summable (fun j : ℕ => |d (j+(n+1))|) :=
    ((summable_nat_add_iff (n+1)).2 hd).abs
  have hqT : Tendsto (fun q : ℝ => q*bound) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun q : ℝ => q * bound) := continuous_id.mul continuous_const
    simpa only [zero_mul] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) _ hqT
  filter_upwards [eventually_depth] with q hq
  have hb (j : ℕ) : ‖d ((j+1)+n) * q^(j+1)‖ ≤ |d (j+(n+1))| * q := by
    have hh : ((j+1)+n) = j+(n+1) := by omega
    rw [hh, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq.1.le _)]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [pow_one] using pow_le_pow_of_le_one hq.1.le hq.2.le (by omega : 1 ≤ j+1))
      (abs_nonneg _)
  have hsNorm : Summable (fun j : ℕ => ‖d ((j+1)+n) * q^(j+1)‖) :=
    (hs'.mul_right q).of_nonneg_of_le (fun _ => norm_nonneg _) hb
  have hsAll : Summable (fun j : ℕ => d (j+n) * q^j) :=
    (summable_nat_add_iff 1).mp hsNorm.of_norm
  rw [hsAll.tsum_eq_zero_add, dist_eq_norm]
  simp only [zero_add, pow_zero, mul_one, add_sub_cancel_left]
  calc
    _ ≤ ∑' j : ℕ, ‖d ((j+1)+n) * q^(j+1)‖ := norm_tsum_le_tsum_norm hsNorm
    _ ≤ (∑' j : ℕ, |d (j+(n+1))| * q) := hsNorm.tsum_le_tsum hb (hs'.mul_right q)
    _ = q * bound := by rw [tsum_mul_right, mul_comm]

private theorem power_series_zero_coefficients {d : ℕ → ℝ} (hd : Summable d)
    (hz : ∀ q ∈ Ioo (0 : ℝ) 1, ∑' j : ℕ, d j * q^(j+1) = 0) : ∀ n, d n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have heq : (fun q : ℝ => ∑' j : ℕ, d (j + n) * q^j) =ᶠ[𝓝[>] 0] fun _ => 0 := by
      filter_upwards [eventually_depth] with q hq
      have hass : Summable (fun j : ℕ => |d j|) := hd.abs
      have hs : Summable (fun j : ℕ => d j * q^(j+1)) := by
        apply hass.of_norm_bounded
        intro j
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq.1.le _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hq.1.le hq.2.le)
      have hsum : ∑ j ∈ Finset.range n, d j * q^(j+1) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [ih j (Finset.mem_range.mp hj), zero_mul]
      have htail := hs.sum_add_tsum_nat_add n
      rw [hsum, zero_add, hz q hq] at htail
      have hfactor (j : ℕ) : d (j+n) * q^(j+n+1) = d (j+n) * q^j * q^(n+1) := by
        rw [show j+n+1 = j+(n+1) by omega, pow_add, mul_assoc]
      simp_rw [hfactor, tsum_mul_right] at htail
      exact (mul_eq_zero.mp htail).resolve_right (pow_ne_zero _ hq.1.ne')
    apply tendsto_nhds_unique (sum_powers_tail_at_zero d hd n)
    exact (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 0)).congr' heq.symm

private theorem summable_weight_of_first_moment {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hs : Summable (fun n : ℕ => (n + 1 : ℝ) * w n)) : Summable w :=
  hs.of_nonneg_of_le hw fun n => by
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      linarith only [Nat.cast_nonneg (α := ℝ) n]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hn (hw n)

private theorem weights_eq_of_multiplicityProfile_eq {w v : ℕ → ℝ}
    (hw : ∀ n, 0 ≤ w n) (hv : ∀ n, 0 ≤ v n)
    (hsw : Summable (fun n : ℕ => (n + 1 : ℝ) * w n))
    (hsv : Summable (fun n : ℕ => (n + 1 : ℝ) * v n))
    (hp : Set.EqOn (multiplicityProfile w) (multiplicityProfile v) (Icc 0 1)) : w = v := by
  have sw := summable_weight_of_first_moment hw hsw
  have sv := summable_weight_of_first_moment hv hsv
  have hm : (∑' n, w n) = ∑' n, v n := by
    have h := hp (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
    simpa only [multiplicityProfile, sub_self, zero_pow (Nat.succ_ne_zero _), sub_zero,
      mul_one] using h
  let d (n : ℕ) := w n - v n
  have dz : ∀ q ∈ Ioo (0 : ℝ) 1, ∑' n : ℕ, d n * q^(n+1) = 0 := by
    intro q hq
    have hy : 1 - q ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hq.2], by linarith [hq.1]⟩
    have profile w (hw : ∀ n, 0 ≤ w n) (hs : Summable w) :
        multiplicityProfile w (1 - q) = (∑' n, w n) - ∑' n : ℕ, w n * q^(n+1) := by
      have hqpow : Summable (fun n : ℕ => w n * q^(n+1)) :=
        hs.of_nonneg_of_le (fun n => mul_nonneg (hw _) (pow_nonneg hq.1.le _))
          (fun n => mul_le_of_le_one_right (hw _) (pow_le_one₀ hq.1.le hq.2.le))
      unfold multiplicityProfile
      simp_rw [sub_sub_cancel, mul_sub, mul_one]
      exact hs.tsum_sub hqpow
    have hp₁ := hp hy
    rw [profile w hw sw, profile v hv sv, hm] at hp₁
    have hp₂ : (∑' n : ℕ, w n * q^(n+1)) = ∑' n : ℕ, v n * q^(n+1) := by
      linarith
    have hswq := sw.of_nonneg_of_le
      (fun n : ℕ => mul_nonneg (hw n) (pow_nonneg hq.1.le (n+1)))
      (fun n => mul_le_of_le_one_right (hw n) (pow_le_one₀ hq.1.le hq.2.le))
    have hsvq := sv.of_nonneg_of_le
      (fun n : ℕ => mul_nonneg (hv n) (pow_nonneg hq.1.le (n+1)))
      (fun n => mul_le_of_le_one_right (hv n) (pow_le_one₀ hq.1.le hq.2.le))
    simp_rw [d, sub_mul]
    rw [hswq.tsum_sub hsvq, hp₂, sub_self]
  exact funext fun n => sub_eq_zero.mp (power_series_zero_coefficients (sw.sub sv) dz n)


/-- First-order coefficient for a nonnegative sequence of multiplicity weights. -/
noncomputable def multiplicityCoefficient (w : ℕ → ℝ) (k : ℝ) : ℝ :=
  4 * Real.pi * (∑' n : ℕ, (n + 1 : ℝ) * w n) -
    (1 + k) * ∫ u : ℝ, multiplicityProfile w ((4 * k / (1 + k)^2) / (1 + u^2))

/-- On `[0,1]` the entire first-order coefficient curve determines the weights at all
positive multiplicities, indexed by `n + 1`, when the first moments are finite. -/
theorem weights_eq_of_coefficient_eq {w v : ℕ → ℝ}
    (hw : ∀ n, 0 ≤ w n) (hv : ∀ n, 0 ≤ v n)
    (hsw : Summable (fun n : ℕ => (n + 1 : ℝ) * w n))
    (hsv : Summable (fun n : ℕ => (n + 1 : ℝ) * v n))
    (heq : EqOn (multiplicityCoefficient w) (multiplicityCoefficient v) (Icc 0 1)) :
    w = v := by
  let depth (k : ℝ) := 4 * k / (1 + k)^2
  let G (w : ℕ → ℝ) (r : ℝ) := ∫ u : ℝ, multiplicityProfile w (r / (1 + u^2))
  have h0 (w : ℕ → ℝ) : G w 0 = 0 := by simp [G, multiplicityProfile]
  have hm : 4 * Real.pi * (∑' n : ℕ, (n + 1 : ℝ) * w n) =
      4 * Real.pi * (∑' n : ℕ, (n + 1 : ℝ) * v n) := by
    have h := heq (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    change 4 * Real.pi * (∑' n : ℕ, (n + 1 : ℝ) * w n) - (1 + 0) * G w (depth 0) =
      4 * Real.pi * (∑' n : ℕ, (n + 1 : ℝ) * v n) - (1 + 0) * G v (depth 0) at h
    have hd0 : depth 0 = 0 := by norm_num [depth]
    simpa only [hd0, h0, mul_zero, sub_zero] using h
  have hd : ContinuousOn depth (Icc 0 1) := by
    intro k hk
    have hk₀ : 0 ≤ k := hk.1
    have hnum : ContinuousAt (fun x : ℝ => 4 * x) k := continuousAt_const.mul continuousAt_id
    have hden : ContinuousAt (fun x : ℝ => (1 + x)^2) k :=
      (continuousAt_const.add continuousAt_id).pow 2
    have hne : ((1 + k)^2 : ℝ) ≠ 0 := by positivity
    exact (hnum.div hden hne).continuousWithinAt
  have hdepth : Icc (0 : ℝ) 1 ⊆ depth '' Icc 0 1 := by
    have hh := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hd
    simpa only [show depth 0 = 0 by norm_num [depth], show depth 1 = 1 by norm_num [depth]] using hh
  have hG : EqOn (G w) (G v) (Icc 0 1) := by
    intro r hr
    obtain ⟨k, hk, rfl⟩ := hdepth hr
    have h := heq hk
    change 4 * Real.pi * (∑' n : ℕ, (n + 1 : ℝ) * w n) - (1 + k) * G w (depth k) =
      4 * Real.pi * (∑' n : ℕ, (n + 1 : ℝ) * v n) - (1 + k) * G v (depth k) at h
    rw [hm] at h
    have hk₀ : 0 ≤ k := hk.1
    exact mul_left_cancel₀ (by positivity) (sub_right_injective h)
  have hp := eqProfile_of_eqDeficits hw hv hsw hsv hG
  have hclosure : closure (Ioo (0 : ℝ) 1) = Icc 0 1 := closure_Ioo zero_ne_one
  apply weights_eq_of_multiplicityProfile_eq hw hv hsw hsv
  exact hp.of_subset_closure (profile_regular hw hsw).1 (profile_regular hv hsv).1
    Ioo_subset_Icc_self (hclosure ▸ Subset.rfl)

end D5.S3.Analytic.ShiftedXiPoisson.MultiplicityInversion
