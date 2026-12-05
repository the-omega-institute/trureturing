/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanTwoGapFixedTail
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanTwoGapFixedTail
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Normed.Group.Tannery]
   utility: none
   digest: Transfer the moving two-gap critical mass limit through a fixed subcritical tail. -/

import Mathlib.Analysis.Normed.Group.Tannery
import D5.S3.Analytic.ShiftedXiPoisson.NymanTwoGapSplitting

/-! # Two moving squared gaps and a fixed subcritical tail -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanTwoGapFixedTail

open Filter MeasureTheory Set
open scoped BigOperators Topology

open NymanFiniteGapMovingDepth
open NymanHigherGapCorrections (gapRemainder higherRemainderMass higherRemainder_integrable)
open NymanTwoGapSplitting
  (singleton pair_sub_mul pair_equal exp_rate_delta rate_tendsto exp_splitIntegral)
open NymanCriticalPairing
  (gapRemainder_eq_positiveRemainder positiveRemainder_scale finite_gap_series_critical_pairing
   positiveRemainder_perm binomialWeight binomialWeight_one_le reciprocalProduct_subcritical_pos
   normalizedRemainder_limit_and_bound criticalKernel_integral higherRemainderMass_binomial_limit)

theorem remainder_cons_sum (r s : ℝ) (rates : List ℝ) (k : ℕ) :
    positiveRemainder (r :: rates) k s =
      (∑ j ∈ Finset.range k, r ^ j * positiveRemainder rates (k - j) s) +
      r ^ k * positiveRemainder (r :: rates) 0 s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [positiveRemainder.eq_3, ih, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub,
      pow_succ', mul_assoc, ← Finset.mul_sum]
    ring

theorem remainder_zero_le_one (rates : List ℝ) (s : ℝ)
    (hrates : ∀ r ∈ rates, 0 ≤ r) (hs : 0 ≤ s) :
    positiveRemainder rates 0 s ≤ 1 := by
  have h := positiveRemainder_difference rates hrates s hs 0
  rw [positiveRemainder.eq_1 rates 0] at h
  simp [reciprocalProduct] at h
  exact sub_nonneg.mp (h ▸ mul_nonneg hs (positiveRemainder_nonneg rates hrates s hs 1))

/-- A fixed subcritical rate multiplies all shifted normalized limits by its geometric sum. -/
theorem remainder_cons_weighted_limit {r s M C : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (hs : 0 ≤ s)
    (rates : ℕ → List ℝ) (hM : 0 ≤ M)
    (W : ℕ → ℝ) (hW : ∀ k, 0 < W k)
    (hInv : Tendsto (fun k => (W k)⁻¹) atTop (𝓝 0))
    (hn : ∀ k r, r ∈ rates k → 0 ≤ r)
    (hbound : ∀ k j, j ≤ k → positiveRemainder (rates k) j s ≤ M * W k)
    (hlim : ∀ i : ℕ, Tendsto (fun k : ℕ =>
      positiveRemainder (rates k) (k - i) s / W k) atTop (𝓝 C))
    (i : ℕ) :
    Tendsto (fun k : ℕ => positiveRemainder (r :: rates k) (k - i) s / W k)
      atTop (𝓝 (C / (1 - r))) := by
  let f (k j : ℕ) := if j < k - i then
    r ^ j * (positiveRemainder (rates k) (k - i - j) s / W k) else 0
  have hsum : Summable (fun j : ℕ => r ^ j) := summable_geometric_of_lt_one hr hr'
  have hpoint (j : ℕ) : Tendsto (f · j) atTop (𝓝 (r ^ j * C)) := by
    refine ((hlim (i + j)).const_mul (r ^ j)).congr' ?_
    filter_upwards [eventually_gt_atTop (i + j)] with k hk
    have hj : j < k - i := by omega
    simp [f, hj, Nat.sub_sub]
  have hdom : ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, ‖f k j‖ ≤ r ^ j * M := by
    refine Eventually.of_forall fun k j => ?_
    have hk : 0 < (k : ℝ) + 1 := by positivity
    by_cases hj : j < k - i
    · have hnonneg := positiveRemainder_nonneg (rates k) (hn k) s hs (k - i - j)
      rw [show f k j = _ from ite_eq_left hj,
        Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr j) (div_nonneg hnonneg (hW k).le))]
      exact mul_le_mul_of_nonneg_left
        ((div_le_iff₀ (hW k)).2 (hbound k _ (by omega))) (pow_nonneg hr j)
    · simp [f, hj, mul_nonneg (pow_nonneg hr j) hM]
  have hsum' := tendsto_tsum_of_dominated_convergence (hsum.mul_right M) hpoint hdom
  rw [tsum_mul_right, tsum_geometric_of_lt_one hr hr'] at hsum'
  have hsumlim : Tendsto (fun k : ℕ =>
      (∑ j ∈ Finset.range (k - i), r ^ j * positiveRemainder (rates k) (k - i - j) s) /
        W k) atTop (𝓝 (C / (1 - r))) := by
    have heq : (1 - r)⁻¹ * C = C / (1 - r) := by ring
    rw [heq] at hsum'
    refine hsum'.congr fun k => ?_
    rw [tsum_eq_sum (s := Finset.range (k - i)) (fun j hj => by
      have hj' : ¬ j < k - i := by simpa only [Finset.mem_range] using hj
      simp [f, hj'])]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [show f k j = _ from ite_eq_left (Finset.mem_range.mp hj), mul_div_assoc]
  have htail : Tendsto (fun k : ℕ =>
      r ^ (k - i) * positiveRemainder (r :: rates k) 0 s / W k) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => ?_) (fun k => ?_) hInv
    · have hn' : ∀ x ∈ r :: rates k, 0 ≤ x := by simpa using And.intro hr (hn k)
      exact div_nonneg (mul_nonneg (pow_nonneg hr _) (positiveRemainder_nonneg _ hn' s hs 0))
        (hW k).le
    · have hn' : ∀ x ∈ r :: rates k, 0 ≤ x := by simpa using And.intro hr (hn k)
      rw [← one_div]
      refine div_le_div_of_nonneg_right ?_ (hW k).le
      simpa only [one_mul] using mul_le_mul (pow_le_one₀ hr hr'.le : r ^ (k - i) ≤ 1)
        (remainder_zero_le_one _ _ hn' hs) (positiveRemainder_nonneg _ hn' s hs 0) zero_le_one
  have h := hsumlim.add htail
  simp only [add_zero] at h
  refine h.congr fun k => ?_
  rw [remainder_cons_sum r s (rates k) (k - i), add_div]

private theorem remainder_cons_normalized_limit {r s M C : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (hs : 0 ≤ s)
    (rates : ℕ → List ℝ) (hM : 0 ≤ M)
    (hn : ∀ k r, r ∈ rates k → 0 ≤ r)
    (hbound : ∀ k j, j ≤ k → positiveRemainder (rates k) j s ≤ M * ((k : ℝ) + 1))
    (hlim : ∀ i : ℕ, Tendsto (fun k : ℕ =>
      positiveRemainder (rates k) (k - i) s / ((k : ℝ) + 1)) atTop (𝓝 C))
    (i : ℕ) :
    Tendsto (fun k : ℕ => positiveRemainder (r :: rates k) (k - i) s / ((k : ℝ) + 1))
      atTop (𝓝 (C / (1 - r))) :=
  remainder_cons_weighted_limit hr hr' hs rates hM (fun k => (k : ℝ) + 1)
    (fun _ => by positivity)
    (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
    hn hbound hlim i

private theorem shifted_cutoff_ratio (i j : ℕ) :
    Tendsto (fun k : ℕ => ((k - i + j : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat ((j : ℝ) - i)).const_add 1
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop i] with k hk
  have hk₀ : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [Nat.cast_add, Nat.cast_sub hk.le]
  field_simp [hk₀]
  ring

private theorem moving_rate_power_limit (α : ℝ) (i j : ℕ) :
    Tendsto (fun k : ℕ => Real.exp (α / (k : ℝ)) ^ (k - i + j)) atTop
      (𝓝 (Real.exp α)) := by
  have h := (shifted_cutoff_ratio i j).mul_const α
  rw [one_mul] at h
  have h' := (Real.continuous_exp.continuousAt (x := α)).tendsto.comp h
  refine h'.congr fun k => ?_
  rw [Function.comp_apply, ← Real.exp_nat_mul]
  congr 1
  ring

private theorem moving_pair_shifted_limit (α β s : ℝ) (hs : 0 ≤ s) (i : ℕ) :
    Tendsto (fun k : ℕ => positiveRemainder [Real.exp (α / (k : ℝ)),
      Real.exp (β / (k : ℝ))] (k - i) s / ((k : ℝ) + 1)) atTop
      (𝓝 ((∫ x in (0 : ℝ)..1, Real.exp (x * α + (1 - x) * β)) / (1 + s))) := by
  rw [exp_splitIntegral]
  let r (a : ℝ) (k : ℕ) := Real.exp (a / (k : ℝ))
  have hr (a : ℝ) : Tendsto (r a) atTop (𝓝 1) := by
    simpa only [r, one_mul] using rate_tendsto 1 a
  have hden : 1 + s ≠ 0 := by positivity
  have hrecip (a : ℝ) :
      Tendsto (fun k => (1 + s * r a k)⁻¹) atTop (𝓝 ((1 + s)⁻¹)) := by
    apply Tendsto.inv₀ _ hden
    simpa only [mul_one] using ((hr a).const_mul s).const_add 1
  have hratio : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / (k : ℝ)) atTop (𝓝 1) := by
    simpa using shifted_cutoff_ratio 0 1
  by_cases hab : α = β
  · subst β
    rw [ite_eq_left rfl]
    have hi : Tendsto (fun k : ℕ => (↑(k - i) : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
      have h := (shifted_cutoff_ratio i 0).div hratio one_ne_zero
      rw [div_one] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
      have hk₀ : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      simp only [Nat.add_zero, Pi.div_apply]
      field_simp [hk₀]
    have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have h := (moving_rate_power_limit α i 0).mul
      (((hi.mul (hrecip α)).add ((hrecip α).pow 2 |>.mul hinv)))
    simp only [mul_zero, add_zero, one_mul] at h
    rw [← div_eq_mul_inv] at h
    refine h.congr fun k => ?_
    change r α k ^ (k - i) *
        ((↑(k - i) : ℝ) / ((k : ℝ) + 1) * (1 + s * r α k)⁻¹ +
          ((1 + s * r α k)⁻¹) ^ 2 * ((k : ℝ) + 1)⁻¹) = _
    rw [pair_equal]
    ring
  · rw [ite_eq_right hab]
    have hn (a : ℝ) : Tendsto (fun k => r a k ^ (k - i + 1) * (1 + s * r a k)⁻¹)
        atTop (𝓝 (Real.exp a * (1 + s)⁻¹)) :=
      (moving_rate_power_limit a i 1).mul (hrecip a)
    have hδ : Tendsto (fun k : ℕ => ((k : ℝ) + 1) * (r α k - r β k)) atTop (𝓝 (α - β)) := by
      have hexp : Tendsto (fun k : ℕ => (k : ℝ) * (r α k - r β k)) atTop (𝓝 (α - β)) := by
        simpa only [r, one_mul] using exp_rate_delta 1 α β
      have h := hratio.mul hexp
      rw [one_mul] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
      have hk₀ : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      field_simp [hk₀]
    have h := ((hn α).sub (hn β)).div hδ (sub_ne_zero.mpr hab)
    have hlim : (Real.exp α * (1 + s)⁻¹ - Real.exp β * (1 + s)⁻¹) / (α - β) =
        ((Real.exp α - Real.exp β) / (α - β)) / (1 + s) := by ring
    rw [hlim] at h
    refine h.congr' ?_
    filter_upwards [hδ (eventually_ne_nhds (sub_ne_zero.mpr hab))] with k hk
    change (_ - _) / (((k : ℝ) + 1) * (r α k - r β k)) = _
    rw [← pair_sub_mul (Real.exp_pos _).le (Real.exp_pos _).le hs]
    have hk' := (mul_ne_zero_iff.mp hk).2
    field_simp [hk']
    ring

private theorem moving_pair_bound (α β s : ℝ) (hs : 0 ≤ s) (k j : ℕ) (hj : j ≤ k) :
    positiveRemainder [Real.exp (α / (k : ℝ)), Real.exp (β / (k : ℝ))] j s ≤
      Real.exp (max |α| |β|) * ((k : ℝ) + 1) := by
  let c := max |α| |β|
  let R := Real.exp (c / (k : ℝ))
  let r := Real.exp (α / (k : ℝ))
  let t := Real.exp (β / (k : ℝ))
  have hc : 0 ≤ c := (abs_nonneg α).trans (le_max_left ..)
  have hR : 0 ≤ R := (Real.exp_pos _).le
  have hr : r ≤ R := Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right ((le_abs_self α).trans (le_max_left ..)) (by positivity))
  have ht : t ≤ R := Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right ((le_abs_self β).trans (le_max_right ..)) (by positivity))
  have hpos : ∀ x ∈ [r, t], 0 ≤ x := by
    simp [r, t, (Real.exp_pos _).le]
  have hrecip : 0 ≤ (1 + s * t)⁻¹ ∧ (1 + s * t)⁻¹ ≤ 1 := by
    refine ⟨by positivity, (inv_le_one₀ (show 0 < 1 + s * t by positivity)).2 ?_⟩
    exact le_add_of_nonneg_right (by positivity)
  have hpair (j : ℕ) : positiveRemainder [r, t] j s ≤ R ^ j * ((j : ℝ) + 1) := by
    induction j with
    | zero => simpa using remainder_zero_le_one [r, t] s hpos hs
    | succ j ih =>
      rw [positiveRemainder.eq_3, singleton]
      calc
        _ ≤ R ^ (j + 1) * 1 + R * (R ^ j * ((j : ℝ) + 1)) :=
          add_le_add (mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le ht _) hrecip.2
            hrecip.1 (by positivity)) (mul_le_mul hr ih
            (positiveRemainder_nonneg _ hpos _ hs _) hR)
        _ = _ := by push_cast; rw [pow_succ]; ring
  have hjk : (j : ℝ) / (k : ℝ) ≤ 1 := by
    by_cases hk : k = 0
    · simp [hk]
    · exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hk)).2 (by exact_mod_cast hj)
  have hp : R ^ j ≤ Real.exp c := by
    dsimp [R]
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    calc
      _ = c * ((j : ℝ) / (k : ℝ)) := by ring
      _ ≤ c := mul_le_of_le_one_right hc hjk
  exact (hpair j).trans (mul_le_mul hp (by exact_mod_cast Nat.succ_le_succ hj)
    (by positivity) (Real.exp_pos _).le)

theorem remainder_cons_bound {r M s : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hs : 0 ≤ s)
    (rates : List ℝ) (hn : ∀ x ∈ rates, 0 ≤ x) (hM : 1 ≤ M) (k : ℕ)
    (hbound : ∀ j ≤ k, positiveRemainder rates j s ≤ M) :
    ∀ j ≤ k, positiveRemainder (r :: rates) j s ≤ M / (1 - r) := by
  have hden : 0 < 1 - r := sub_pos.mpr hr'
  have hn' : ∀ x ∈ r :: rates, 0 ≤ x := by simpa using And.intro hr hn
  intro j
  induction j with
  | zero =>
    intro _
    exact (remainder_zero_le_one (r :: rates) s hn' hs).trans
      ((le_div_iff₀ hden).2 (by linarith))
  | succ j ih =>
    intro hj
    rw [positiveRemainder.eq_3]
    calc
      _ ≤ M + r * (M / (1 - r)) :=
        add_le_add (hbound (j + 1) hj) (mul_le_mul_of_nonneg_left (ih (by omega)) hr)
      _ = _ := by field_simp [hden.ne']; ring

private theorem moving_pair_tail_limit_and_bound (α β s : ℝ) (hs : 0 ≤ s) (tail : List ℝ)
    (htail : ∀ x ∈ tail, 0 ≤ x ∧ x < 1) :
    let pg := reciprocalProduct tail (-1)
    let rates (k : ℕ) := tail ++ [Real.exp (α / (k : ℝ)), Real.exp (β / (k : ℝ))]
    (∀ i : ℕ, Tendsto (fun k : ℕ => positiveRemainder (rates k) (k - i) s / ((k : ℝ) + 1))
      atTop (𝓝 ((∫ x in (0 : ℝ)..1, Real.exp (x * α + (1 - x) * β)) * pg / (1 + s)))) ∧
    1 ≤ pg ∧ ∀ k j : ℕ, j ≤ k →
      positiveRemainder (rates k) j s ≤ Real.exp (max |α| |β|) * pg * ((k : ℝ) + 1) := by
  let E := Real.exp (max |α| |β|)
  have hE : 1 ≤ E := by
    rw [← Real.exp_zero, Real.exp_le_exp]
    exact (abs_nonneg α).trans (le_max_left ..)
  induction tail with
  | nil =>
    simp only [List.nil_append, reciprocalProduct, List.map_nil, List.prod_nil, mul_one]
    exact ⟨moving_pair_shifted_limit α β s hs, le_rfl, moving_pair_bound α β s hs⟩
  | cons r tail ih =>
    have hr := htail r (List.mem_cons_self ..)
    obtain ⟨hlim, hpg, hbound⟩ := ih (fun x hx => htail x (List.mem_cons_of_mem _ hx))
    let pg := reciprocalProduct tail (-1)
    have hpg' : reciprocalProduct (r :: tail) (-1) = pg / (1 - r) := by
      simp only [reciprocalProduct, List.map_cons, List.prod_cons, neg_mul, one_mul, pg]
      rw [div_eq_mul_inv, sub_eq_add_neg, mul_comm]
    have hrates (k : ℕ) : ∀ x ∈ tail ++ [Real.exp (α / (k : ℝ)), Real.exp (β / (k : ℝ))],
        0 ≤ x := by
      intro x hx
      rcases List.mem_append.mp hx with ht | ht
      · exact (htail x (List.mem_cons_of_mem _ ht)).1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> positivity
    dsimp only [List.cons_append] at hlim hbound ⊢
    rw [hpg']
    refine ⟨fun i => ?_, (le_div_iff₀ (sub_pos.mpr hr.2)).2 (by linarith [hr.1]), ?_⟩
    · have h := remainder_cons_normalized_limit hr.1 hr.2 hs _ (by positivity : 0 ≤ E * pg)
        hrates hbound hlim i
      convert h using 2
      let I := ∫ x in (0 : ℝ)..1, Real.exp (x * α + (1 - x) * β)
      change I * (pg / (1 - r)) / (1 + s) = I * pg / (1 + s) / (1 - r)
      ring
    · intro k j hj
      have hM : 1 ≤ E * pg * ((k : ℝ) + 1) := by
        have h₁ : 1 ≤ E * pg := one_le_mul_of_one_le_of_one_le hE hpg
        have h₂ : 1 ≤ (k : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg k)
        exact one_le_mul_of_one_le_of_one_le h₁ h₂
      have h := remainder_cons_bound hr.1 hr.2 hs _ (hrates k) hM (k := k) (hbound k) j hj
      convert h using 1
      change E * (pg / (1 - r)) * _ = E * pg * _ / (1 - r)
      ring

/-- Two moving squared gap rates followed by a fixed gap vector. -/
noncomputable def splitTailGapVector {N : ℕ} (v α β : ℝ) (q : Fin N → ℝ) (k : ℕ) :
    Fin (N + 1 + 1) → ℝ :=
  Fin.cons (Real.sqrt (v * Real.exp (α / (k : ℝ))))
    (Fin.cons (Real.sqrt (v * Real.exp (β / (k : ℝ)))) q)

private theorem splitTailGapVector_rates {N : ℕ} {v : ℝ} (hv : 0 ≤ v)
    (α β : ℝ) (q : Fin N → ℝ) (k : ℕ) :
    (List.ofFn fun j => (splitTailGapVector v α β q k j) ^ 2) =
      [v * Real.exp (α / (k : ℝ)), v * Real.exp (β / (k : ℝ))] ++
        List.ofFn (fun j => (q j) ^ 2) := by
  simp only [splitTailGapVector, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
    Real.sq_sqrt (mul_nonneg hv (Real.exp_pos _).le), List.cons_append, List.nil_append]

private theorem moving_tail_normalized_gap {N : ℕ} {v : ℝ} (hv : 0 < v) (α β : ℝ)
    (q : Fin N → ℝ) (hq : ∀ j, (q j) ^ 2 < v) (s : ℝ) (hs : 0 ≤ s) :
    let pg := reciprocalProduct ((List.ofFn fun j => (q j) ^ 2).map (· / v)) (-1)
    let f (k : ℕ) :=
      positiveRemainder (List.ofFn fun j => (splitTailGapVector v α β q k j) ^ 2) k s /
        (v ^ k * ((k : ℝ) + 1))
    Tendsto f atTop
      (𝓝 ((∫ x in (0 : ℝ)..1, Real.exp (x * α + (1 - x) * β)) * pg / (1 + v * s))) ∧
    ∀ k, 0 ≤ f k ∧ f k ≤ Real.exp (max |α| |β|) * pg := by
  let tail := List.ofFn fun j => (q j) ^ 2
  let scaled := tail.map (· / v)
  have hscaled : ∀ x ∈ scaled, 0 ≤ x ∧ x < 1 := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    exact ⟨div_nonneg (sq_nonneg _) hv.le, (div_lt_one hv).2 (hq j)⟩
  have hscale (k : ℕ) :
      positiveRemainder (List.ofFn fun j => (splitTailGapVector v α β q k j) ^ 2) k s /
        (v ^ k * ((k : ℝ) + 1)) =
      positiveRemainder (scaled ++ [Real.exp (α / (k : ℝ)), Real.exp (β / (k : ℝ))])
        k (v * s) / ((k : ℝ) + 1) := by
    have hp := List.perm_append_comm
      (l₁ := [v * Real.exp (α / (k : ℝ)), v * Real.exp (β / (k : ℝ))]) (l₂ := tail)
    rw [splitTailGapVector_rates hv.le]
    rw [positiveRemainder_perm hp (by
      intro x hx
      obtain hx | hx := List.mem_append.mp hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> positivity
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
        positivity) s hs k]
    have hmap :
        (scaled ++ [Real.exp (α / (k : ℝ)), Real.exp (β / (k : ℝ))]).map (v * ·) =
          tail ++ [v * Real.exp (α / (k : ℝ)), v * Real.exp (β / (k : ℝ))] := by
      have hcancel (x : ℝ) : v * (x / v) = x := by field_simp [hv.ne']
      simp [scaled, List.map_append, List.map_map, Function.comp_def, hcancel]
    rw [← hmap, positiveRemainder_scale]
    exact mul_div_mul_left _ _ (pow_ne_zero _ hv.ne')
  have h := moving_pair_tail_limit_and_bound α β (v * s) (mul_nonneg hv.le hs) scaled hscaled
  refine ⟨(by simpa only [Nat.sub_zero] using (h.1 0).congr fun k => (hscale k).symm), fun k => ?_⟩
  dsimp only
  rw [hscale k]
  refine ⟨div_nonneg (positiveRemainder_nonneg _ ?_ _ (mul_nonneg hv.le hs) _) (by positivity),
    (div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)).2 (h.2.2 k k le_rfl)⟩
  intro x hx
  obtain hx | hx := List.mem_append.mp hx
  · exact (hscaled x hx).1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> positivity

private theorem moving_tail_binomial_limit (m N : ℕ) {a b v : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hcrit : b * v = 1) (d : ℕ) {depthTail : List ℝ}
    (hdepth : (depthRates m a).Perm (List.replicate (d + 1) b ++ depthTail))
    (hdt : ∀ r ∈ depthTail, 0 ≤ r ∧ r < b)
    (α β : ℝ) (q : Fin N → ℝ) (hq : ∀ j, (q j) ^ 2 < v) :
    let pd := reciprocalProduct (depthTail.map (· / b)) (-1)
    let pg := reciprocalProduct ((List.ofFn fun j => (q j) ^ 2).map (· / v)) (-1)
    let C := (a ^ m)⁻¹ * b ^ (N + 2) * pd * pg / Real.sqrt b
    Tendsto (fun k : ℕ => higherRemainderMass m k (N + 1) a (splitTailGapVector v α β q k) /
      (binomialWeight d (N + 1 + k + 1) * ((k : ℝ) + 1))) atTop
      (𝓝 (C * ∫ x in (0 : ℝ)..1, Real.exp (x * α + (1 - x) * β))) := by
  let n := N + 1
  let p := splitTailGapVector v α β q
  let I := ∫ x in (0 : ℝ)..1, Real.exp (x * α + (1 - x) * β)
  let pd := reciprocalProduct (depthTail.map (· / b)) (-1)
  let pg := reciprocalProduct ((List.ofFn fun j => (q j) ^ 2).map (· / v)) (-1)
  let c := (a ^ m)⁻¹ * b ^ (n + 1)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hv : 0 < v := pos_of_mul_pos_right (hcrit ▸ zero_lt_one) hb.le
  have hb1 : 1 ≤ b := by
    have hmem : (1 : ℝ) ∈ depthRates m a := by simp [depthRates]
    rcases List.mem_append.mp (hdepth.mem_iff.mp hmem) with hmax | htail
    · exact (List.eq_of_mem_replicate hmax).le
    · exact (hdt 1 htail).2.le
  have hpd : 0 < pd := reciprocalProduct_subcritical_pos (by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact (div_lt_one hb).2 (hdt r hr).2)
  let w (k : ℕ) := binomialWeight d (n + k + 1) * ((k : ℝ) + 1)
  let fd (u : ℝ) (j : ℕ) :=
    positiveRemainder (depthRates m a) j (u ^ 2) / (b ^ j * binomialWeight d j)
  let fg (u : ℝ) (k : ℕ) :=
    positiveRemainder (List.ofFn fun j => (p k j) ^ 2) k (u ^ 2)⁻¹ /
      (v ^ k * ((k : ℝ) + 1))
  let f (k : ℕ) (u : ℝ) :=
    gapRemainder k n (p k) u * depthRemainder m (n + k + 1) a (u ^ 2) / w k
  let K (u : ℝ) := (1 + b * u ^ 2)⁻¹ * (1 + v * (u ^ 2)⁻¹)⁻¹
  let g (u : ℝ) := (c * pd * pg * I) * K u
  have heq (k : ℕ) (u : ℝ) (hu : 0 < u) : f k u = c * (fd u (n + k + 1) * fg u k) := by
    have hrate : b ^ (n + k + 1) * v ^ k = b ^ (n + 1) := by
      rw [show n + k + 1 = (n + 1) + k by omega, pow_add, mul_assoc, ← mul_pow, hcrit,
        one_pow, mul_one]
    dsimp only [f, w, c, fd, fg]
    rw [gapRemainder_eq_positiveRemainder k n _ _ hu, depthRemainder, div_mul_div_comm]
    have hden : b ^ (n + k + 1) * binomialWeight d (n + k + 1) *
        (v ^ k * ((k : ℝ) + 1)) = b ^ (n + 1) * (binomialWeight d (n + k + 1) * ((k : ℝ) + 1)) := by
      rw [← hrate]
      ring
    rw [hden]
    field_simp [hb.ne', (zero_lt_one.trans_le (binomialWeight_one_le d (n + k + 1))).ne']
    exact mul_comm _ _
  have hDCT : Tendsto (fun k : ℕ => ∫ u in Ioi (0 : ℝ), f k u) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ), g u)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ => c * pd * (Real.exp (max |α| |β|) * pg) * (1 + u ^ 2)⁻¹) ?_ ?_
      ((integrable_inv_one_add_sq.const_mul _).integrableOn) ?_
    · exact Eventually.of_forall fun k =>
        ((higherRemainder_integrable m k n ha (p k)).div_const _).aestronglyMeasurable
    · refine Eventually.of_forall fun k => ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
      obtain ⟨hd0, hd1⟩ := (normalizedRemainder_limit_and_bound hb hdt d hdepth
        (u ^ 2) (sq_nonneg u)).2 (n + k + 1)
      obtain ⟨hg0, hg1⟩ := (moving_tail_normalized_gap hv α β q hq (u ^ 2)⁻¹ (by positivity)).2 k
      change 0 ≤ fd u (n + k + 1) at hd0
      change fd u (n + k + 1) ≤ pd / (1 + b * u ^ 2) at hd1
      change 0 ≤ fg u k at hg0
      change fg u k ≤ Real.exp (max |α| |β|) * pg at hg1
      have hd : fd u (n + k + 1) ≤ pd * (1 + u ^ 2)⁻¹ := by
        refine hd1.trans ?_
        rw [← div_eq_mul_inv]
        apply div_le_div_of_nonneg_left hpd.le (by positivity)
        gcongr
        exact le_mul_of_one_le_left (sq_nonneg u) hb1
      rw [heq k u (mem_Ioi.mp hu), Real.norm_of_nonneg (mul_nonneg hc (mul_nonneg hd0 hg0))]
      calc
        _ ≤ c * ((pd * (1 + u ^ 2)⁻¹) * (Real.exp (max |α| |β|) * pg)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hd hg1 hg0 (by positivity)) hc
        _ = _ := by ring
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
      have hd := (normalizedRemainder_limit_and_bound hb hdt d hdepth
        (u ^ 2) (sq_nonneg u)).1
      have hg := (moving_tail_normalized_gap hv α β q hq (u ^ 2)⁻¹ (by positivity)).1
      have hs : Tendsto (fun k : ℕ => n + k + 1) atTop atTop := by
        simpa only [add_assoc, add_comm n] using tendsto_add_atTop_nat (n + 1)
      have h := ((hd.comp hs).mul hg).const_mul c
      have ht := h.congr fun k => (heq k u (mem_Ioi.mp hu)).symm
      convert ht using 2
      change c * pd * pg * I * ((1 + b * _)⁻¹ * (1 + v * _)⁻¹) =
        c * (pd / (1 + b * _) * (I * pg / (1 + v * _)))
      ring
  have hmass (k : ℕ) : (4 / Real.pi) * (∫ u in Ioi (0 : ℝ), f k u) =
      higherRemainderMass m k n a (p k) / w k := by
    rw [higherRemainderMass]
    dsimp only [f]
    rw [integral_div]
    ring
  have hvalue : (4 / Real.pi) * (∫ u in Ioi (0 : ℝ), g u) =
      (c * pd * pg / Real.sqrt b) * I := by
    dsimp only [g, K]
    rw [integral_const_mul, mul_left_comm, criticalKernel_integral hb hcrit]
    ring
  have h := hDCT.const_mul (4 / Real.pi)
  rw [hvalue] at h
  exact h.congr hmass

/-- At the critical radius, a fixed strictly subcritical tail contributes the same
reciprocal product as in the fixed two-gap tie. -/
theorem twoGapSplitting_fixedTail_critical_limit (m N : ℕ) {a b v : ℝ}
    (ha : 0 < a) (hcrit : b * v = 1) (d : ℕ) {depthTail : List ℝ}
    (hdepth : (depthRates m a).Perm (List.replicate (d + 1) b ++ depthTail))
    (hdt : ∀ r ∈ depthTail, r < b) (α β : ℝ) (q : Fin N → ℝ)
    (hq : ∀ j, (q j) ^ 2 < v) :
    let C := (a ^ m)⁻¹ * b ^ (N + 2) * reciprocalProduct (depthTail.map (· / b)) (-1) *
      reciprocalProduct ((List.ofFn fun j => (q j) ^ 2).map (· / v)) (-1) /
      (Real.sqrt b * (d.factorial : ℝ))
    Tendsto (fun k : ℕ => higherRemainderMass m k (N + 1) a (splitTailGapVector v α β q k) /
      (k : ℝ) ^ (d + 1)) atTop
      (𝓝 (C * ∫ x in (0 : ℝ)..1, Real.exp (x * α + (1 - x) * β))) := by
  have hb₀ : 0 ≤ b := depthRates_nonneg m ha b (hdepth.mem_iff.mpr (by simp [List.replicate_succ]))
  have hb : 0 < b := lt_of_le_of_ne hb₀ (fun h => by simp [← h] at hcrit)
  have hv : 0 < v := pos_of_mul_pos_right (hcrit ▸ zero_lt_one) hb.le
  have hdt' (r : ℝ) (hr : r ∈ depthTail) : 0 ≤ r ∧ r < b :=
    ⟨depthRates_nonneg m ha r (hdepth.mem_iff.mpr (List.mem_append_right _ hr)), hdt r hr⟩
  let qt := List.ofFn fun j => (q j) ^ 2
  have hqt (r : ℝ) (hr : r ∈ qt) : 0 ≤ r ∧ r < v := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    exact ⟨sq_nonneg _, hq j⟩
  let n := N + 1
  let p₀ := splitTailGapVector v 0 0 q 0
  have hgap : (List.ofFn fun j => (p₀ j) ^ 2).Perm (List.replicate (1 + 1) v ++ qt) := by
    dsimp only [p₀]
    rw [splitTailGapVector_rates hv.le]
    simp [qt]
  have hfixed := finite_gap_series_critical_pairing m n ha p₀ hb hcrit d 1 hdepth hgap hdt' hqt
  let pd := reciprocalProduct (depthTail.map (· / b)) (-1)
  let pg := reciprocalProduct (qt.map (· / v)) (-1)
  let C₀ := (a ^ m)⁻¹ * b ^ (N + 2) * pd * pg / Real.sqrt b
  let C := (a ^ m)⁻¹ * b ^ (N + 2) * pd * pg / (Real.sqrt b * (d.factorial : ℝ))
  have hC : 0 < C := by
    simpa only [n, Nat.factorial_one, Nat.cast_one, mul_one, C, pd, pg] using hfixed.1
  have hC₀ : 0 < C₀ := by
    have heq : C₀ = C * (d.factorial : ℝ) := by
      dsimp only [C₀, C]
      field_simp [(Real.sqrt_pos.mpr hb).ne', (Nat.cast_pos.mpr (Nat.factorial_pos d)).ne']
    rw [heq]
    exact mul_pos hC (Nat.cast_pos.mpr (Nat.factorial_pos d))
  let W (k : ℕ) := binomialWeight d (n + k + 1) * ((k : ℝ) + 1)
  let A₀ (k : ℕ) := higherRemainderMass m k n a p₀
  let A (k : ℕ) := higherRemainderMass m k n a (splitTailGapVector v α β q k)
  let I := ∫ x in (0 : ℝ)..1, Real.exp (x * α + (1 - x) * β)
  have h₀ : Tendsto (fun k : ℕ => A₀ k / W k) atTop (𝓝 C₀) := by
    have h := higherRemainderMass_binomial_limit m n ha p₀ hb hcrit d 1 hdepth hgap hdt' hqt
    simpa only [W, A₀, n, binomialWeight, Nat.choose_one_right, Nat.cast_add, Nat.cast_one, C₀, pd, pg]
      using h
  have hm : Tendsto (fun k : ℕ => A k / W k) atTop (𝓝 (C₀ * I)) :=
    moving_tail_binomial_limit m N ha hb hcrit d hdepth hdt' α β q hq
  have hquot : Tendsto (fun k : ℕ => A k / A₀ k) atTop (𝓝 I) := by
    have h := hm.div h₀ hC₀.ne'
    rw [mul_comm C₀ I, mul_div_cancel_right₀ _ hC₀.ne'] at h
    refine h.congr fun k => ?_
    have hw : 0 < W k := mul_pos (zero_lt_one.trans_le (binomialWeight_one_le _ _)) (by positivity)
    simp only [Pi.div_apply]
    exact div_div_div_cancel_right₀ hw.ne' _ _
  have hp : Tendsto (fun k : ℕ => A₀ k / (k : ℝ) ^ (d + 1)) atTop (𝓝 C) := by
    simpa only [A₀, C, n, pd, pg, Nat.factorial_one, Nat.cast_one, mul_one] using hfixed.2.1
  have hnonzero : ∀ᶠ k : ℕ in atTop, A₀ k ≠ 0 := by
    have h : ∀ᶠ k : ℕ in atTop, A₀ k / W k ≠ 0 := h₀.eventually_ne hC₀.ne'
    exact h.mono fun k hk hzero => hk (by simp [hzero])
  have h := hp.mul hquot
  refine h.congr' ?_
  filter_upwards [hnonzero] with k hk
  field_simp [hk]
  rfl

end D5.S3.Analytic.ShiftedXiPoisson.NymanTwoGapFixedTail
