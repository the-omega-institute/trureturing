/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanTwoGapSplitting
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanTwoGapSplitting
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.SpecialFunctions.Integrals.Basic]
   utility: none
   digest: Determine the critical mass limit for two squared gaps that split on the cutoff scale. -/

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import D5.S3.Analytic.ShiftedXiPoisson.NymanMovingRadius

/-! # Two moving squared gaps at the critical radius -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanTwoGapSplitting

open NymanFiniteGapMovingDepth
open NymanHigherGapCorrections (gapRemainder higherRemainderMass higherRemainder_integrable)
open NymanCriticalPairing (gapRemainder_eq_positiveRemainder finite_gap_series_critical_pairing)
open NymanMovingRadius (higherRemainderMass_moving_critical_limit)
open Filter MeasureTheory Set
open scoped Topology

private theorem singleton (r s : ℝ) (k : ℕ) :
    positiveRemainder [r] k s = r ^ k * (1 + s * r)⁻¹ := by
  induction k with
  | zero => simp [positiveRemainder, reciprocalProduct]
  | succ k ih =>
    rw [positiveRemainder.eq_3, positiveRemainder.eq_2, ih, pow_succ]
    ring

private theorem pair_sub_mul {r t s : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hs : 0 ≤ s) (k : ℕ) :
    (r - t) * positiveRemainder [r, t] k s =
      r ^ (k + 1) * (1 + s * r)⁻¹ - t ^ (k + 1) * (1 + s * t)⁻¹ := by
  induction k with
  | zero =>
    have hr' : 0 < 1 + s * r := by positivity
    have ht' : 0 < 1 + s * t := by positivity
    simp only [positiveRemainder.eq_1, reciprocalProduct, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, Nat.zero_add, pow_one]
    field_simp [hr'.ne', ht'.ne']
    ring
  | succ k ih =>
    rw [positiveRemainder.eq_3, singleton, mul_add, mul_left_comm (r - t) r, ih]
    simp only [pow_succ]
    ring

private theorem pair_equal (r s : ℝ) (k : ℕ) :
    positiveRemainder [r, r] k s =
      r ^ k * ((k : ℝ) * (1 + s * r)⁻¹ + ((1 + s * r)⁻¹) ^ 2) := by
  induction k with
  | zero =>
    simp [positiveRemainder, reciprocalProduct, pow_two]
  | succ k ih =>
    rw [positiveRemainder.eq_3, singleton, ih, Nat.cast_succ, pow_succ]
    ring

private theorem inv_cast_pos_tendsto :
    Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  exact inv_pos.mpr (show (0 : ℝ) < (k : ℝ) by exact_mod_cast hk)

private theorem exp_first_order (a : ℝ) :
    Tendsto (fun k : ℕ => (k : ℝ) * (Real.exp (a / k) - 1)) atTop (𝓝 a) := by
  have hd : HasDerivAt (fun x : ℝ => Real.exp (a * x)) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).exp
  simpa [Function.comp_def, div_eq_mul_inv, smul_eq_mul] using
    hd.tendsto_slope_zero_right.comp inv_cast_pos_tendsto

private theorem exp_rate_delta (v a b : ℝ) :
    Tendsto (fun k : ℕ => (k : ℝ) * (v * Real.exp (a / k) - v * Real.exp (b / k)))
      atTop (𝓝 (v * (a - b))) := by
  have h := (tendsto_const_nhds (x := v)).mul ((exp_first_order a).sub (exp_first_order b))
  convert h using 1
  ext k
  ring

private theorem rate_tendsto (v a : ℝ) :
    Tendsto (fun k : ℕ => v * Real.exp (a / k)) atTop (𝓝 v) := by
  have hinv : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) :=
    inv_cast_pos_tendsto.mono_right nhdsWithin_le_nhds
  have hsmall := (tendsto_const_nhds (x := a)).mul hinv
  simp only [mul_zero] at hsmall
  have he := (Real.continuous_exp.continuousAt (x := (0 : ℝ))).tendsto.comp hsmall
  simpa only [Real.exp_zero, mul_one, div_eq_mul_inv, Function.comp_def] using
    (tendsto_const_nhds (x := v)).mul he

private theorem rate_power_eq {v a : ℝ} {k : ℕ} (hk : 0 < k) :
    (v * Real.exp (a / (k : ℝ))) ^ k = v ^ k * Real.exp a := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [mul_pow, ← Real.exp_nat_mul]
  congr 2
  field_simp

private theorem scaled_rate_ratio_bound {r s : ℝ} (v : ℝ) (hr : 0 < r) (hs : 0 ≤ s) :
    |r * ((1 + s * v) / (1 + s * r)) - v| ≤ |r - v| := by
  have hden : 0 < 1 + s * r := by positivity
  have h : r * ((1 + s * v) / (1 + s * r)) - v = (r - v) / (1 + s * r) := by
    field_simp [hden.ne']
    ring
  rw [h, abs_div, abs_of_pos hden]
  exact div_le_self (abs_nonneg _) (le_add_of_nonneg_right (by positivity))

private theorem twoRate_weighted_error {v r t s U V q : ℝ} {k : ℕ}
    (hv : 0 < v) (hr : 0 < r) (ht : 0 < t) (hs : 0 ≤ s) (hk : 0 < k)
    (hU : r ^ k = v ^ k * U) (hV : t ^ k = v ^ k * V) :
    |((k : ℝ) * (r - t)) *
        ((1 + s * v) * (positiveRemainder [r, t] k s / (v ^ k * k))) -
      ((k : ℝ) * (r - t)) * q| ≤
    |U| * |r - v| + |V| * |t - v| + |v * (U - V) - ((k : ℝ) * (r - t)) * q| := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have heq : ((k : ℝ) * (r - t)) *
      ((1 + s * v) * (positiveRemainder [r, t] k s / (v ^ k * k))) =
      U * (r * ((1 + s * v) / (1 + s * r))) -
        V * (t * ((1 + s * v) / (1 + s * t))) := by
    calc
      _ = (1 + s * v) * ((r - t) * positiveRemainder [r, t] k s) / v ^ k := by
        field_simp [hkR, hv.ne']
      _ = _ := by
        rw [pair_sub_mul hr.le ht.le hs k, pow_succ, pow_succ, hU, hV]
        field_simp [hv.ne']
  rw [heq]
  let X := r * ((1 + s * v) / (1 + s * r))
  let Y := t * ((1 + s * v) / (1 + s * t))
  have hrw : U * X - V * Y - ((k : ℝ) * (r - t)) * q =
      (U * (X - v) - V * (Y - v)) + (v * (U - V) - ((k : ℝ) * (r - t)) * q) := by ring
  change |U * X - V * Y - ((k : ℝ) * (r - t)) * q| ≤ _
  rw [hrw]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  have htriangle : |U * (X - v) - V * (Y - v)| ≤ |U * (X - v)| + |V * (Y - v)| := by
    simpa using (abs_sub_le (U * (X - v)) 0 (V * (Y - v)))
  refine htriangle.trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (scaled_rate_ratio_bound v hr hs) (abs_nonneg U))
    (mul_le_mul_of_nonneg_left (scaled_rate_ratio_bound v ht hs) (abs_nonneg V))

private theorem twoRate_uniform_compare {v a b : ℝ} (hv : 0 < v) (hab : a ≠ b)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ s : ℝ, 0 ≤ s →
      |positiveRemainder [v * Real.exp (a / k), v * Real.exp (b / k)] k s -
        ((Real.exp a - Real.exp b) / (a - b)) * positiveRemainder [v, v] k s| ≤
      ε * positiveRemainder [v, v] k s := by
  let r (e : ℝ) (k : ℕ) := v * Real.exp (e / (k : ℝ))
  let q := (Real.exp a - Real.exp b) / (a - b)
  let d (k : ℕ) := (k : ℝ) * (r a k - r b k)
  let E (k : ℕ) := |Real.exp a| * |r a k - v| + |Real.exp b| * |r b k - v| +
    |v * (Real.exp a - Real.exp b) - d k * q|
  have hd : Tendsto d atTop (𝓝 (v * (a - b))) := exp_rate_delta v a b
  have hdlim : v * (a - b) ≠ 0 := mul_ne_zero hv.ne' (sub_ne_zero.mpr hab)
  have hqd : v * (Real.exp a - Real.exp b) - (v * (a - b)) * q = 0 := by
    dsimp [q]
    field_simp [sub_ne_zero.mpr hab]
    ring
  have hr (e : ℝ) : Tendsto (fun k => r e k - v) atTop (𝓝 0) := by
    simpa only [sub_self] using (rate_tendsto v e).sub (tendsto_const_nhds (x := v))
  have hq : Tendsto (fun k => v * (Real.exp a - Real.exp b) - d k * q) atTop (𝓝 0) := by
    rw [← hqd]
    exact tendsto_const_nhds.sub (hd.mul_const q)
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa only [E, abs_zero, mul_zero, add_zero] using
      (((hr a).abs.const_mul |Real.exp a|).add ((hr b).abs.const_mul |Real.exp b|)).add hq.abs
  have hInv : Tendsto (fun k : ℕ => |q| / (k : ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop _
  have hTotal : Tendsto (fun k : ℕ => E k / |d k| + |q| / (k : ℝ)) atTop (𝓝 0) := by
    have hquot : Tendsto (fun k : ℕ => E k / |d k|) atTop (𝓝 (0 / |v * (a - b)|)) :=
      hE.div hd.abs (abs_ne_zero.mpr hdlim)
    simpa only [zero_div, add_zero] using hquot.add hInv
  have hd_ne : ∀ᶠ k in atTop, d k ≠ 0 := hd (eventually_ne_nhds hdlim)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hd_ne, hTotal.eventually (gt_mem_nhds hε)]
    with k hk hdk hsmall s hs
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
  have hra : 0 < r a k := mul_pos hv (Real.exp_pos _)
  have hrb : 0 < r b k := mul_pos hv (Real.exp_pos _)
  have hden : 0 < 1 + s * v := by positivity
  let nrm := (1 + s * v) / (v ^ k * (k : ℝ))
  have hnrm : 0 < nrm := by dsimp [nrm]; positivity
  let split := positiveRemainder [r a k, r b k] k s
  let fixed := positiveRemainder [v, v] k s
  have hmain : |nrm * split - q| ≤ E k / |d k| := by
    have he := twoRate_weighted_error hv hra hrb hs hk
      (show (r a k) ^ k = v ^ k * Real.exp a from rate_power_eq hk)
      (show (r b k) ^ k = v ^ k * Real.exp b from rate_power_eq hk) (q := q)
    have he' : |d k * (nrm * split - q)| ≤ E k := by
      simpa only [nrm, split, d, E, mul_sub, div_mul_eq_mul_div, mul_div_assoc] using he
    rw [abs_mul] at he'
    exact (le_div_iff₀ (abs_pos.mpr hdk)).2 (by simpa only [mul_comm] using he')
  have hfixed : nrm * fixed = 1 + (1 + s * v)⁻¹ / (k : ℝ) := by
    dsimp only [nrm, fixed]
    rw [pair_equal]
    field_simp [hv.ne', hkr.ne', hden.ne']
  have hδ : 0 ≤ (1 + s * v)⁻¹ / (k : ℝ) := by positivity
  have hδle : (1 + s * v)⁻¹ / (k : ℝ) ≤ 1 / (k : ℝ) := by
    apply (div_le_div_iff_of_pos_right hkr).2
    exact (inv_le_one₀ hden).2 (by linarith [mul_nonneg hs hv.le])
  have haux : |q - q * (nrm * fixed)| ≤ |q| / (k : ℝ) := by
    rw [hfixed, show q - q * (1 + (1 + s * v)⁻¹ / (k : ℝ)) =
      -q * ((1 + s * v)⁻¹ / (k : ℝ)) by ring, abs_mul, abs_neg, abs_of_nonneg hδ]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hδle (abs_nonneg q)
  have habs : |nrm * (split - q * fixed)| ≤ E k / |d k| + |q| / (k : ℝ) := by
    rw [show nrm * (split - q * fixed) =
      (nrm * split - q) + (q - q * (nrm * fixed)) by ring]
    exact (abs_add_le _ _).trans (add_le_add hmain haux)
  have hupper : ε ≤ ε * (nrm * fixed) := by
    rw [hfixed]
    exact le_mul_of_one_le_right hε.le (by linarith)
  rw [abs_mul, abs_of_pos hnrm] at habs
  change |split - q * fixed| ≤ ε * fixed
  apply le_of_mul_le_mul_left _ hnrm
  calc
    nrm * |split - q * fixed| ≤ E k / |d k| + |q| / (k : ℝ) := habs
    _ ≤ ε := hsmall.le
    _ ≤ ε * (nrm * fixed) := hupper
    _ = nrm * (ε * fixed) := by ring

private theorem mass_compare_of_gap_compare (m k n : ℕ) {a c ε : ℝ} (ha : 0 < a)
    (p p₀ : Fin (n + 1) → ℝ)
    (h : ∀ u > 0, |gapRemainder k n p u - c * gapRemainder k n p₀ u| ≤
      ε * gapRemainder k n p₀ u) :
    |higherRemainderMass m k n a p - c * higherRemainderMass m k n a p₀| ≤
      ε * higherRemainderMass m k n a p₀ := by
  let D (u : ℝ) := depthRemainder m (n + k + 1) a (u ^ 2)
  let F (u : ℝ) := gapRemainder k n p u * D u
  let G (u : ℝ) := gapRemainder k n p₀ u * D u
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hF : Integrable F μ := higherRemainder_integrable m k n ha p
  have hG : Integrable G μ := higherRemainder_integrable m k n ha p₀
  have hI : Integrable (fun u => F u - c * G u) μ := hF.sub (hG.const_mul c)
  have hbound : ∀ᵐ u ∂μ, |F u - c * G u| ≤ ε * G u := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    have hu' := mem_Ioi.mp hu
    have hD : 0 ≤ D u := (depthRemainder_bound m (n + k) ha (sq_pos_of_pos hu')).1
    rw [show F u - c * G u = (gapRemainder k n p u - c * gapRemainder k n p₀ u) * D u by
      dsimp [F, G]; ring, abs_mul, abs_of_nonneg hD]
    simpa only [G, mul_assoc] using mul_le_mul_of_nonneg_right (h u hu') hD
  have hIabs := abs_integral_le_integral_abs (μ := μ) (f := fun u => F u - c * G u)
  have hMono := integral_mono_ae hI.abs (hG.const_mul ε) hbound
  rw [integral_sub hF (hG.const_mul c), integral_const_mul] at hIabs
  rw [integral_const_mul] at hMono
  have hC : 0 ≤ 4 / Real.pi := by positivity
  change |(4 / Real.pi) * (∫ u, F u ∂μ) - c * ((4 / Real.pi) * (∫ u, G u ∂μ))| ≤ _
  rw [show (4 / Real.pi) * (∫ u, F u ∂μ) - c * ((4 / Real.pi) * (∫ u, G u ∂μ)) =
    (4 / Real.pi) * ((∫ u, F u ∂μ) - c * (∫ u, G u ∂μ)) by ring, abs_mul,
    abs_of_nonneg hC]
  simpa only [higherRemainderMass, μ, G, D, mul_left_comm ε] using
    mul_le_mul_of_nonneg_left (hIabs.trans hMono) hC

/-- Positive gaps whose squared rates approach a common value on the cutoff scale. -/
noncomputable def splitGapVector (v α β : ℝ) (k : ℕ) : Fin 2 → ℝ :=
  ![Real.sqrt (v * Real.exp (α / k)), Real.sqrt (v * Real.exp (β / k))]

private theorem splitGaps_rates {v : ℝ} (hv : 0 ≤ v) (α β : ℝ) (k : ℕ) :
    (List.ofFn fun i => (splitGapVector v α β k i) ^ 2) =
      [v * Real.exp (α / k), v * Real.exp (β / k)] := by
  simp [splitGapVector, List.ofFn_succ, Real.sq_sqrt (mul_nonneg hv (Real.exp_pos _).le)]

private theorem fixedGaps_rates {v : ℝ} (hv : 0 ≤ v) :
    (List.ofFn fun _ : Fin 2 => (Real.sqrt v) ^ 2) = [v, v] := by
  simp [List.ofFn_succ, Real.sq_sqrt hv]

private theorem mass_twoRate_compare (m : ℕ) {a v α β : ℝ} (ha : 0 < a)
    (hv : 0 < v) (hαβ : α ≠ β) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      |higherRemainderMass m k 1 a (splitGapVector v α β k) -
        ((Real.exp α - Real.exp β) / (α - β)) *
        higherRemainderMass m k 1 a (fun _ => Real.sqrt v)| ≤
      ε * higherRemainderMass m k 1 a (fun _ => Real.sqrt v) := by
  filter_upwards [twoRate_uniform_compare hv hαβ hε] with k hk
  apply mass_compare_of_gap_compare m k 1 ha
  intro u hu
  rw [gapRemainder_eq_positiveRemainder k 1 _ _ hu,
    gapRemainder_eq_positiveRemainder k 1 _ _ hu, splitGaps_rates hv.le, fixedGaps_rates hv.le]
  exact hk (u ^ 2)⁻¹ (by positivity)

private theorem exp_splitIntegral (α β : ℝ) :
    (∫ x in (0 : ℝ)..1, Real.exp (x * α + (1 - x) * β)) =
      if α = β then Real.exp α else (Real.exp α - Real.exp β) / (α - β) := by
  split_ifs with h
  · subst β
    simp [show ∀ x : ℝ, x * α + (1 - x) * α = α by intro x; ring]
  · let F (x : ℝ) := Real.exp (x * (α - β) + β) / (α - β)
    have hderiv (x : ℝ) : HasDerivAt F (Real.exp (x * α + (1 - x) * β)) x := by
      have hlinear := (((hasDerivAt_id x).mul_const (α - β)).add_const β)
      have h := hlinear.exp.div_const (α - β)
      simpa [F, show x * α + (1 - x) * β = x * (α - β) + β by ring,
        mul_div_cancel_right₀ _ (sub_ne_zero.mpr ‹α ≠ β›)] using h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) (by
      exact Continuous.intervalIntegrable (by fun_prop) _ _)]
    dsimp [F]
    rw [show 1 * (α - β) + β = α by ring, show 0 * (α - β) + β = β by ring, sub_div]

private theorem tendsto_div_of_relative_compare {f g N : ℕ → ℝ} {q C : ℝ}
    (hN : ∀ᶠ k in atTop, 0 < N k)
    (hg : Tendsto (fun k => g k / N k) atTop (𝓝 C))
    (hc : ∀ ε > 0, ∀ᶠ k in atTop, |f k - q * g k| ≤ ε * g k) :
    Tendsto (fun k => f k / N k) atTop (𝓝 (q * C)) := by
  have hzero : Tendsto (fun k => f k / N k - q * (g k / N k)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hconst : 0 < |C| + 1 := by positivity
    let δ := ε / (|C| + 1)
    have hδ : 0 < δ := div_pos hε hconst
    filter_upwards [hN, hc δ hδ, hg.abs.eventually (gt_mem_nhds (lt_add_of_pos_right _ zero_lt_one))]
      with k hk hrel hgb
    rw [Real.dist_eq, sub_zero, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hk]
    calc
      _ ≤ δ * (g k / N k) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hrel hk.le
      _ ≤ δ * |g k / N k| := mul_le_mul_of_nonneg_left (le_abs_self _) hδ.le
      _ < δ * (|C| + 1) := mul_lt_mul_of_pos_left hgb hδ
      _ = ε := by dsimp [δ]; field_simp [hconst.ne']
  simpa only [zero_add, sub_add_cancel] using hzero.add (hg.const_mul q)

/-- The critical mass limit for two splitting gaps. -/
theorem twoGapSplitting_critical_limit (m : ℕ) {a b v : ℝ}
    (ha : 0 < a) (hcrit : b * v = 1)
    (d : ℕ) {depthTail : List ℝ}
    (hdepth : (depthRates m a).Perm (List.replicate (d + 1) b ++ depthTail))
    (hdt : ∀ r ∈ depthTail, r < b) (α β : ℝ) :
    let C := (a ^ m)⁻¹ * b ^ 2 * reciprocalProduct (depthTail.map (· / b)) (-1) /
      (Real.sqrt b * (d.factorial : ℝ))
    Tendsto (fun k : ℕ => higherRemainderMass m k 1 a (splitGapVector v α β k) / (k : ℝ) ^ (d + 1))
      atTop (𝓝 (C * ∫ x in (0 : ℝ)..1, Real.exp (x * α + (1 - x) * β))) := by
  dsimp only
  rw [exp_splitIntegral, mul_comm]
  have hb₀ : 0 ≤ b := depthRates_nonneg m ha b (hdepth.mem_iff.mpr (by simp [List.replicate_succ]))
  have hb : 0 < b := lt_of_le_of_ne hb₀ (fun h => by simp [← h] at hcrit)
  have hv : 0 < v := pos_of_mul_pos_right (hcrit ▸ zero_lt_one) hb.le
  have hdt' (r : ℝ) (hr : r ∈ depthTail) : 0 ≤ r ∧ r < b :=
    ⟨depthRates_nonneg m ha r (hdepth.mem_iff.mpr (List.mem_append_right _ hr)), hdt r hr⟩
  let fixed : Fin 2 → ℝ := fun _ => Real.sqrt v
  have hgap : (List.ofFn fun i => (fixed i) ^ 2).Perm (List.replicate (1 + 1) v ++ []) := by
    change (List.ofFn fun _ : Fin 2 => (Real.sqrt v) ^ 2).Perm [v, v]
    rw [fixedGaps_rates hv.le]
  have hfixed := (finite_gap_series_critical_pairing m 1 ha fixed hb hcrit d 1 hdepth hgap hdt'
    (by simp)).2.1
  have hbase : Tendsto (fun k : ℕ => higherRemainderMass m k 1 a fixed / (k : ℝ) ^ (d + 1))
      atTop (𝓝 ((a ^ m)⁻¹ * b ^ 2 * reciprocalProduct (depthTail.map (· / b)) (-1) /
        (Real.sqrt b * (d.factorial : ℝ)))) := by
    simpa [reciprocalProduct] using hfixed
  by_cases h : α = β
  · subst β
    simp only [ite_eq_left rfl]
    let c (k : ℕ) := Real.sqrt (Real.exp (α / (k : ℝ)))
    have hc : Tendsto c atTop (𝓝 1) := by
      have hsmall := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop α
      have he := (Real.continuous_exp.continuousAt (x := (0 : ℝ))).tendsto.comp hsmall
      simp only [Function.comp_def, Real.exp_zero] at he
      simpa only [c, Real.sqrt_one] using he.sqrt
    have hMove := higherRemainderMass_moving_critical_limit m 1 ha fixed hcrit d 1
      hdepth hgap hdt (by simp) c hc
    have h' := hMove.const_mul (Real.exp α)
    simp only [List.map_nil, reciprocalProduct, List.prod_nil, mul_one,
      Nat.factorial_one, Nat.cast_one] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have hpow : (c k ^ 2) ^ k = Real.exp α := by
      rw [show c k ^ 2 = Real.exp (α / (k : ℝ)) from Real.sq_sqrt (Real.exp_pos _).le,
        ← Real.exp_nat_mul]
      congr 1
      field_simp
    have heq : (fun i => c k * fixed i) = splitGapVector v α α k := by
      funext i
      fin_cases i <;>
        simp [c, fixed, splitGapVector, Real.sqrt_mul hv.le, mul_comm]
    rw [heq, hpow]
    ring_nf
    field_simp [(Real.exp_pos α).ne']
  · simp only [ite_eq_right h]
    refine tendsto_div_of_relative_compare ?_ hbase (fun ε hε => mass_twoRate_compare m ha hv h hε)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
    positivity

end D5.S3.Analytic.ShiftedXiPoisson.NymanTwoGapSplitting
