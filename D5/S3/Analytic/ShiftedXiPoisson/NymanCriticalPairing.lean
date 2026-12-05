/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanCriticalPairing
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanCriticalPairing
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Asymptotics.SpecificAsymptotics]
   utility: none
   digest: Determine how tied poles and gaps govern the paired series at the critical radius. -/

/-
Copyright 2026 The Omega Institute

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0
-/
import D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapSeries
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Data.Nat.Choose.Sum

/-! # Remainders at the critical finite-gap radius -/

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanCriticalPairing

open NymanFiniteGapMovingDepth
open NymanHigherGapCorrections (gapMoment gapRemainder gapRemainder_adjacent gapRemainder_bounds
  gapRemainder_zero higherRemainderMass higherRemainder_integrable)
open NymanMultipleGapCompensation (nodeFactor)
open NymanZeroDepthResolventCorrection (profile profile_moment profile_pow_integrable)
open NymanFiniteGapSeries (finiteGapSeriesTerm recurrence_pair)
open MeasureTheory Set

private theorem reciprocalProduct_scale (rates : List ℝ) (c s : ℝ) :
    reciprocalProduct (rates.map (c * ·)) s = reciprocalProduct rates (c * s) := by
  induction rates with
  | nil => simp [reciprocalProduct]
  | cons rate rates ih =>
    simp only [List.map_cons, reciprocalProduct, List.prod_cons] at ih ⊢
    rw [ih, show s * (c * rate) = c * s * rate by ring]

private theorem positiveRemainder_scale (rates : List ℝ) (c s : ℝ) (order : ℕ) :
    positiveRemainder (rates.map (c * ·)) order s =
      c ^ order * positiveRemainder rates order (c * s) := by
  induction rates generalizing order with
  | nil => cases order <;> simp [positiveRemainder, reciprocalProduct]
  | cons rate rates tail =>
    induction order with
    | zero => simpa [positiveRemainder] using reciprocalProduct_scale (rate :: rates) c s
    | succ order ih =>
      rw [List.map_cons, positiveRemainder, positiveRemainder, tail, ← List.map_cons, ih, pow_succ]
      ring

private theorem sum_positiveRemainder_succ_cons (rate : ℝ) (rates : List ℝ)
    (s : ℝ) (order : ℕ) :
    (∑ j ∈ Finset.range (order + 1), positiveRemainder (rate :: rates) j s) =
      positiveRemainder (rate :: rates) 0 s +
        ((∑ j ∈ Finset.range (order + 1), positiveRemainder rates j s) -
          positiveRemainder rates 0 s) +
        rate * (∑ j ∈ Finset.range order, positiveRemainder (rate :: rates) j s) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ' _ order]
  simp only [positiveRemainder, Finset.sum_add_distrib, Finset.mul_sum]
  ring

private theorem summable_positiveRemainder (rates : List ℝ) (s : ℝ) (hs : 0 ≤ s)
    (hr : ∀ rate ∈ rates, 0 ≤ rate ∧ rate < 1) :
    Summable (fun order : ℕ => positiveRemainder rates order s) := by
  induction rates with
  | nil =>
    refine summable_of_sum_range_le (c := 1) (positiveRemainder_nonneg [] (by simp) s hs) ?_
    intro order
    have h : ∀ j : ℕ, positiveRemainder [] j s = if j = 0 then 1 else 0 := by
      intro j
      cases j <;> simp [positiveRemainder, reciprocalProduct]
    cases order with
    | zero => simp
    | succ order =>
      rw [Finset.sum_eq_single 0]
      · simp [h]
      · intro j _ hj
        simp [h, hj]
      · simp
  | cons rate rates ih =>
    have hrate := hr rate (List.mem_cons_self ..)
    have htail (r : ℝ) (h : r ∈ rates) := hr r (List.mem_cons_of_mem _ h)
    have ht := ih htail
    let r₀ := positiveRemainder (rate :: rates) 0 s
    let total := ∑' j : ℕ, positiveRemainder rates j s
    have hn : ∀ j, 0 ≤ positiveRemainder (rate :: rates) j s :=
      positiveRemainder_nonneg _ (fun r h => (hr r h).1) s hs
    have htn : ∀ j, 0 ≤ positiveRemainder rates j s :=
      positiveRemainder_nonneg _ (fun r h => (htail r h).1) s hs
    have hden : 0 < 1 - rate := sub_pos.mpr hrate.2
    let bound := (r₀ + total) / (1 - rate)
    refine summable_of_sum_range_le (c := bound) hn ?_
    intro order
    cases order with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact div_nonneg (add_nonneg (hn 0) (tsum_nonneg htn)) hden.le
    | succ order =>
      let current := ∑ j ∈ Finset.range (order + 1), positiveRemainder (rate :: rates) j s
      let previous := ∑ j ∈ Finset.range order, positiveRemainder (rate :: rates) j s
      have hprevious : previous ≤ current := by
        dsimp [previous, current]
        rw [Finset.sum_range_succ]
        exact le_add_of_nonneg_right (hn order)
      have hpartial := ht.sum_le_tsum (Finset.range (order + 1)) (fun j _ => htn j)
      have heq := sum_positiveRemainder_succ_cons rate rates s order
      change current = r₀ + ((∑ j ∈ Finset.range (order + 1),
        positiveRemainder rates j s) - positiveRemainder rates 0 s) + rate * previous at heq
      change current ≤ bound
      exact (le_div_iff₀ hden).mpr (by
        linarith only [heq, htn 0, hpartial, mul_le_mul_of_nonneg_left hprevious hrate.1])

open Filter Topology

private theorem tsum_positiveRemainder (rates : List ℝ) (s : ℝ) (hs : 0 ≤ s)
    (hr : ∀ rate ∈ rates, 0 ≤ rate ∧ rate < 1) :
    (∑' order : ℕ, positiveRemainder rates order s) =
      (reciprocalProduct rates (-1) + s * reciprocalProduct rates s) / (1 + s) := by
  induction rates with
  | nil =>
    have heq : (fun j : ℕ => positiveRemainder [] j s) =
        fun j => if j = 0 then 1 else 0 := by
      funext j
      cases j <;> simp [positiveRemainder, reciprocalProduct]
    rw [heq, tsum_ite_eq]
    simp [reciprocalProduct, div_self (by positivity : 1 + s ≠ 0)]
  | cons rate rates ih =>
    have hrate := hr rate (List.mem_cons_self ..)
    have htail (r : ℝ) (h : r ∈ rates) := hr r (List.mem_cons_of_mem _ h)
    let C := fun j => positiveRemainder (rate :: rates) j s
    let T := fun j => positiveRemainder rates j s
    let u := ∑' j : ℕ, C j
    let v := ∑' j : ℕ, T j
    have hc := (summable_positiveRemainder (rate :: rates) s hs hr).hasSum.tendsto_sum_nat
    have ht := (summable_positiveRemainder rates s hs htail).hasSum.tendsto_sum_nat
    have hc' := (tendsto_add_atTop_iff_nat 1).mpr hc
    have ht' := (tendsto_add_atTop_iff_nat 1).mpr ht
    have hrhs : Tendsto (fun n : ℕ => C 0 +
        ((∑ j ∈ Finset.range (n + 1), T j) - T 0) +
        rate * ∑ j ∈ Finset.range n, C j) atTop
        (𝓝 (C 0 + (v - T 0) + rate * u)) :=
      (tendsto_const_nhds.add (ht'.sub tendsto_const_nhds)).add (hc.const_mul rate)
    have hsum : u = C 0 + (v - T 0) + rate * u := by
      refine tendsto_nhds_unique hc' (hrhs.congr fun n => ?_)
      exact (sum_positiveRemainder_succ_cons rate rates s n).symm
    have hc0 : C 0 = reciprocalProduct (rate :: rates) s := by
      simp only [C, positiveRemainder]
    have ht0 : T 0 = reciprocalProduct rates s := by
      simp only [T, positiveRemainder]
    have hr0 : 0 ≤ rate := hrate.1
    have hC : (1 + s * rate) * C 0 = T 0 := by
      rw [hc0, ht0]
      simp only [reciprocalProduct, List.map_cons, List.prod_cons]
      field_simp [show 1 + s * rate ≠ 0 by positivity]
    have hP : (1 - rate) * reciprocalProduct (rate :: rates) (-1) =
        reciprocalProduct rates (-1) := by
      simp only [reciprocalProduct, List.map_cons, List.prod_cons, neg_one_mul, ← sub_eq_add_neg]
      field_simp [sub_ne_zero.mpr hrate.2.ne']
    have hV : (1 + s) * v = reciprocalProduct rates (-1) + s * T 0 := by
      change (1 + s) * (∑' j : ℕ, positiveRemainder rates j s) = _
      rw [ih htail, ht0]
      field_simp [show 1 + s ≠ 0 by positivity]
    rw [← hc0]
    change u = (reciprocalProduct (rate :: rates) (-1) + s * C 0) / (1 + s)
    apply (eq_div_iff (show 1 + s ≠ 0 by positivity)).2
    apply mul_left_cancel₀ (sub_ne_zero.mpr hrate.2.ne')
    linear_combination (1 + s) * hsum + hV + hC - hP

private theorem positiveRemainder_one_cons (rates : List ℝ) (s : ℝ) (order : ℕ) :
    positiveRemainder (1 :: rates) order s =
      (∑ j ∈ Finset.range (order + 1), positiveRemainder rates j s) -
        positiveRemainder rates 0 s + positiveRemainder (1 :: rates) 0 s := by
  induction order with
  | zero => simp
  | succ order ih =>
    have hstep : positiveRemainder (1 :: rates) (order + 1) s =
        positiveRemainder rates (order + 1) s + positiveRemainder (1 :: rates) order s := by
      simp only [positiveRemainder.eq_3, one_mul]
    rw [hstep, ih, Finset.sum_range_succ (n := order + 1)]
    ring

private theorem positiveRemainder_one_cons_limit (rates : List ℝ) (s : ℝ)
    (hs : 0 ≤ s) (hr : ∀ rate ∈ rates, 0 ≤ rate ∧ rate < 1) :
    Tendsto (fun order : ℕ => positiveRemainder (1 :: rates) order s) atTop
      (𝓝 (reciprocalProduct rates (-1) / (1 + s))) := by
  have hsum := (summable_positiveRemainder rates s hs hr).hasSum.tendsto_sum_nat
  have hshift := (tendsto_add_atTop_iff_nat 1).mpr hsum
  have htarget :
      (∑' order : ℕ, positiveRemainder rates order s) - positiveRemainder rates 0 s +
          positiveRemainder (1 :: rates) 0 s = reciprocalProduct rates (-1) / (1 + s) := by
    rw [tsum_positiveRemainder rates s hs hr]
    simp only [positiveRemainder, reciprocalProduct, List.map_cons, List.prod_cons, mul_one]
    field_simp [show 1 + s ≠ 0 by positivity] <;> ring
  rw [← htarget]
  exact ((hshift.sub tendsto_const_nhds).add tendsto_const_nhds).congr
    (fun order => (positiveRemainder_one_cons rates s order).symm)

private theorem reciprocalProduct_perm {left right : List ℝ} (h : left.Perm right) (s : ℝ) :
    reciprocalProduct left s = reciprocalProduct right s :=
  (h.map fun rate => (1 + s * rate)⁻¹).prod_eq

private theorem positiveRemainder_swap (a b : ℝ) (rates : List ℝ) (s : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) (order : ℕ) :
    positiveRemainder (a :: b :: rates) order s =
      positiveRemainder (b :: a :: rates) order s := by
  let X := fun j => positiveRemainder (a :: rates) j s
  let Y := fun j => positiveRemainder (b :: rates) j s
  let A := fun j => positiveRemainder (a :: b :: rates) j s
  let B := fun j => positiveRemainder (b :: a :: rates) j s
  have h : ∀ j : ℕ, A j = B j ∧ a * (A j - X j) = b * (A j - Y j) := by
    intro j
    induction j with
    | zero =>
      have hab : A 0 = B 0 := by
        simp only [A, B, positiveRemainder.eq_1]
        exact reciprocalProduct_perm (List.Perm.swap _ _ _) s
      refine ⟨hab, ?_⟩
      have h₁ : 1 + s * a ≠ 0 := by positivity
      have h₂ : 1 + s * b ≠ 0 := by positivity
      simp only [A, X, Y, positiveRemainder.eq_1, reciprocalProduct, List.map_cons, List.prod_cons]
      field_simp [h₁, h₂] <;> ring
    | succ j ih =>
      have hA : A (j + 1) = Y (j + 1) + a * A j := by
        simp only [A, Y, positiveRemainder.eq_3]
      have hB : B (j + 1) = X (j + 1) + b * B j := by
        simp only [B, X, positiveRemainder.eq_3]
      have hX : X (j + 1) = positiveRemainder rates (j + 1) s + a * X j := by
        simp only [X, positiveRemainder.eq_3]
      have hY : Y (j + 1) = positiveRemainder rates (j + 1) s + b * Y j := by
        simp only [Y, positiveRemainder.eq_3]
      refine ⟨?_, ?_⟩
      · rw [hA, hB, hX, hY, ← ih.1]
        linear_combination ih.2
      · rw [hA, hX, hY]
        linear_combination a * ih.2
  exact (h order).1

private theorem positiveRemainder_perm {left right : List ℝ} (h : left.Perm right)
    (hr : ∀ rate ∈ left, 0 ≤ rate) (s : ℝ) (hs : 0 ≤ s) (order : ℕ) :
    positiveRemainder left order s = positiveRemainder right order s := by
  induction h generalizing order with
  | nil => rfl
  | cons rate h ih =>
    induction order with
    | zero =>
      simp only [positiveRemainder.eq_1]
      exact reciprocalProduct_perm (h.cons rate) s
    | succ order ihOrder =>
      simp only [positiveRemainder.eq_3, ihOrder]
      rw [ih (fun r hmem => hr r (List.mem_cons_of_mem _ hmem))]
  | swap a b l =>
    apply positiveRemainder_swap _ _ _ _ _ _ hs
    · exact hr _ (by simp)
    · exact hr _ (by simp)
  | trans h₁ h₂ ih₁ ih₂ =>
    exact (ih₁ hr order).trans (ih₂ (fun rate hm => hr rate (h₁.mem_iff.mpr hm)) order)

open Asymptotics

private def binomialWeight (degree order : ℕ) : ℝ :=
  ((order + degree).choose degree : ℝ)

private theorem binomialWeight_one_le (degree order : ℕ) :
    1 ≤ binomialWeight degree order := by
  unfold binomialWeight
  exact_mod_cast Nat.choose_pos (Nat.le_add_left degree order)

private theorem sum_binomialWeight (degree order : ℕ) :
    ∑ j ∈ Finset.range (order + 1), binomialWeight degree j =
      binomialWeight (degree + 1) order := by
  unfold binomialWeight
  exact_mod_cast Nat.sum_range_add_choose order degree

private theorem tendsto_sum_div_binomialWeight {f : ℕ → ℝ} {c : ℝ} (degree : ℕ)
    (hf : Tendsto (fun n => f n / binomialWeight degree n) atTop (𝓝 c)) :
    Tendsto (fun n => (∑ j ∈ Finset.range (n + 1), f j) / binomialWeight (degree + 1) n)
      atTop (𝓝 c) := by
  let g := binomialWeight degree
  have gpos (n : ℕ) : 0 < g n := zero_lt_one.trans_le (binomialWeight_one_le degree n)
  have hdiv : Tendsto (fun n => (f n - c * g n) / g n) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n => f n / g n - c) atTop (𝓝 0) := by
      simpa only [sub_self] using hf.sub (tendsto_const_nhds (x := c))
    refine hsub.congr fun n => ?_
    rw [sub_div, mul_div_cancel_right₀ _ (gpos n).ne']
  have ho : (fun n => f n - c * g n) =o[atTop] g :=
    (isLittleO_iff_tendsto (fun n hz => ((gpos n).ne' hz).elim)).mpr hdiv
  have hsum : Tendsto (fun n => ∑ j ∈ Finset.range n, g j) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    calc
      (n : ℝ) = ∑ _ ∈ Finset.range n, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => binomialWeight_one_le degree j
  have hsmall := (ho.sum_range (fun n => (gpos n).le) hsum).tendsto_div_nhds_zero
  have hshift := (tendsto_add_atTop_iff_nat 1).mpr hsmall
  have hnorm (n : ℕ) :
      (∑ j ∈ Finset.range (n + 1), (f j - c * g j)) /
        (∑ j ∈ Finset.range (n + 1), g j) =
      (∑ j ∈ Finset.range (n + 1), f j) / binomialWeight (degree + 1) n - c := by
    change _ / (∑ j ∈ Finset.range (n + 1), binomialWeight degree j) = _
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [g, sum_binomialWeight, sub_div]
    rw [mul_div_cancel_right₀ _ (zero_lt_one.trans_le (binomialWeight_one_le _ _)).ne']
  have hzero := hshift.congr hnorm
  simpa only [zero_add, sub_add_cancel] using hzero.add (tendsto_const_nhds (x := c))

private theorem binomialWeight_succ_tendsto_atTop (degree : ℕ) :
    Tendsto (binomialWeight (degree + 1)) atTop atTop := by
  refine tendsto_atTop_mono (fun order : ℕ => ?_) tendsto_natCast_atTop_atTop
  rw [← sum_binomialWeight]
  calc
    (order : ℝ) ≤ (order : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
    _ = ∑ _ ∈ Finset.range (order + 1), (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun j _ => binomialWeight_one_le degree j

private theorem positiveRemainder_replicate_one_limit (rates : List ℝ) (s : ℝ)
    (hs : 0 ≤ s) (hr : ∀ rate ∈ rates, 0 ≤ rate ∧ rate < 1) (degree : ℕ) :
    Tendsto (fun order : ℕ =>
      positiveRemainder (List.replicate (degree + 1) 1 ++ rates) order s /
        binomialWeight degree order) atTop (𝓝 (reciprocalProduct rates (-1) / (1 + s))) := by
  induction degree with
  | zero =>
    simpa [binomialWeight] using positiveRemainder_one_cons_limit rates s hs hr
  | succ degree ih =>
    let tail := List.replicate (degree + 1) (1 : ℝ) ++ rates
    have hsum := tendsto_sum_div_binomialWeight degree ih
    have hcorrect := (binomialWeight_succ_tendsto_atTop degree).const_div_atTop
      (positiveRemainder (1 :: tail) 0 s - positiveRemainder tail 0 s)
    refine (by simpa only [add_zero] using hsum.add hcorrect :
      Tendsto (fun order : ℕ =>
        (∑ j ∈ Finset.range (order + 1), positiveRemainder tail j s) /
            binomialWeight (degree + 1) order +
          (positiveRemainder (1 :: tail) 0 s - positiveRemainder tail 0 s) /
            binomialWeight (degree + 1) order) atTop
        (𝓝 (reciprocalProduct rates (-1) / (1 + s)))).congr fun order => ?_
    change _ = positiveRemainder (1 :: tail) order s / _
    rw [← add_div]
    apply congrArg (· / binomialWeight (degree + 1) order)
    rw [positiveRemainder_one_cons tail s order]
    ring

private theorem positiveRemainder_replicate_one_le (rates : List ℝ) (s : ℝ)
    (hs : 0 ≤ s) (hr : ∀ rate ∈ rates, 0 ≤ rate ∧ rate < 1) (degree order : ℕ) :
    positiveRemainder (List.replicate (degree + 1) 1 ++ rates) order s ≤
      binomialWeight degree order * (reciprocalProduct rates (-1) / (1 + s)) := by
  induction degree generalizing order with
  | zero =>
    have hmono : Monotone (fun j : ℕ => positiveRemainder (1 :: rates) j s) := by
      apply monotone_nat_of_le_succ
      intro j
      simp only [positiveRemainder.eq_3, one_mul]
      exact le_add_of_nonneg_left
        (positiveRemainder_nonneg rates (fun r hm => (hr r hm).1) s hs (j + 1))
    have hle : positiveRemainder (1 :: rates) order s ≤
        reciprocalProduct rates (-1) / (1 + s) :=
      ge_of_tendsto (positiveRemainder_one_cons_limit rates s hs hr)
        ((eventually_ge_atTop order).mono fun j hj => hmono hj)
    simpa [binomialWeight] using hle
  | succ degree ih =>
    let tail := List.replicate (degree + 1) (1 : ℝ) ++ rates
    have htail : ∀ r ∈ tail, 0 ≤ r := by
      intro r hm
      rcases List.mem_append.mp hm with hunit | hrest
      · simp [List.eq_of_mem_replicate hunit]
      · exact (hr r hrest).1
    have hzero : positiveRemainder (1 :: tail) 0 s ≤ positiveRemainder tail 0 s := by
      have hinv : (1 + s)⁻¹ ≤ 1 :=
        (inv_le_one₀ (by positivity)).2 (le_add_of_nonneg_right hs)
      rw [show positiveRemainder (1 :: tail) 0 s =
        (1 + s)⁻¹ * positiveRemainder tail 0 s by
          simp [positiveRemainder, reciprocalProduct]]
      exact mul_le_of_le_one_left (positiveRemainder_nonneg tail htail s hs 0) hinv
    change positiveRemainder (1 :: tail) order s ≤ _
    rw [positiveRemainder_one_cons tail s order]
    calc
      _ ≤ ∑ j ∈ Finset.range (order + 1), positiveRemainder tail j s := by linarith
      _ ≤ ∑ j ∈ Finset.range (order + 1),
          binomialWeight degree j * (reciprocalProduct rates (-1) / (1 + s)) :=
        Finset.sum_le_sum fun j _ => ih j
      _ = _ := by rw [← Finset.sum_mul, sum_binomialWeight]

private theorem positiveRemainder_normalize {rates tail : List ℝ} {b : ℝ}
    (hb : 0 < b) (ht : ∀ r ∈ tail, 0 ≤ r) (degree : ℕ)
    (hp : rates.Perm (List.replicate (degree + 1) b ++ tail))
    (s : ℝ) (hs : 0 ≤ s) (order : ℕ) :
    positiveRemainder rates order s / (b ^ order * binomialWeight degree order) =
      positiveRemainder (List.replicate (degree + 1) 1 ++ tail.map (· / b))
        order (b * s) / binomialWeight degree order := by
  have hr : ∀ r ∈ rates, 0 ≤ r := by
    intro r hm
    rcases List.mem_append.mp (hp.mem_iff.mp hm) with hmax | htail
    · rw [List.eq_of_mem_replicate hmax]
      exact hb.le
    · exact ht r htail
  have hmap : (List.replicate (degree + 1) 1 ++ tail.map (· / b)).map (b * ·) =
      List.replicate (degree + 1) b ++ tail := by
    have hcancel (r : ℝ) : b * (r / b) = r := by field_simp [hb.ne']
    simp [List.map_append, List.map_replicate, List.map_map, Function.comp_def, hcancel]
  rw [positiveRemainder_perm hp hr s hs, ← hmap, positiveRemainder_scale]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hb.ne')

private theorem normalizedRemainder_limit_and_bound {rates tail : List ℝ} {b : ℝ}
    (hb : 0 < b) (ht : ∀ r ∈ tail, 0 ≤ r ∧ r < b) (degree : ℕ)
    (hp : rates.Perm (List.replicate (degree + 1) b ++ tail))
    (s : ℝ) (hs : 0 ≤ s) :
    let c := reciprocalProduct (tail.map (· / b)) (-1) / (1 + b * s)
    let f := fun order : ℕ =>
      positiveRemainder rates order s / (b ^ order * binomialWeight degree order)
    Tendsto f atTop (𝓝 c) ∧ ∀ order, 0 ≤ f order ∧ f order ≤ c := by
  dsimp only
  have hsmall : ∀ r ∈ tail.map (· / b), 0 ≤ r ∧ r < 1 := by
    intro r hm
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
    exact ⟨div_nonneg (ht w hw).1 hb.le, (div_lt_one hb).mpr (ht w hw).2⟩
  have heq := positiveRemainder_normalize hb (fun r hm => (ht r hm).1) degree hp s hs
  have hs' := mul_nonneg hb.le hs
  constructor
  · exact (positiveRemainder_replicate_one_limit _ _ hs' hsmall degree).congr
      fun order => (heq order).symm
  · intro order
    rw [heq order]
    have hweight : 0 < binomialWeight degree order :=
      zero_lt_one.trans_le (binomialWeight_one_le degree order)
    refine ⟨div_nonneg (positiveRemainder_nonneg _ ?_ _ hs' _) hweight.le, ?_⟩
    · intro r hm
      rcases List.mem_append.mp hm with hmax | htail
      · rw [List.eq_of_mem_replicate hmax]
        exact zero_le_one
      · exact (hsmall r htail).1
    · exact (div_le_iff₀ hweight).2 (by
        simpa only [mul_comm] using positiveRemainder_replicate_one_le _ _ hs' hsmall degree order)

private theorem gapRemainder_tendsto_gapMoment (order n : ℕ) (p : Fin (n + 1) → ℝ) :
    Tendsto (gapRemainder order n p) atTop (𝓝 (gapMoment order n p)) := by
  have hdecay : Tendsto (fun u : ℝ => (u ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hupper : Tendsto (fun u : ℝ => (u ^ 2)⁻¹ * gapMoment (order + 1) n p)
      atTop (𝓝 0) := by
    simpa only [zero_mul] using hdecay.mul_const (gapMoment (order + 1) n p)
  have hdiff : Tendsto (fun u => gapMoment order n p - gapRemainder order n p u)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      exact sub_nonneg.mpr (gapRemainder_bounds order n p hu).2
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      rw [← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hu), mul_comm,
        gapRemainder_adjacent order n p hu]
      exact (gapRemainder_bounds (order + 1) n p hu).2
  simpa only [sub_zero, sub_sub_cancel] using
    (tendsto_const_nhds (x := gapMoment order n p)).sub hdiff

private theorem gapRemainder_eq_positiveRemainder (order n : ℕ) (p : Fin (n + 1) → ℝ) :
    ∀ u : ℝ, 0 < u →
      gapRemainder order n p u =
        positiveRemainder (List.ofFn (fun i => (p i) ^ 2)) order (u ^ 2)⁻¹ := by
  let rates := List.ofFn (fun i => (p i) ^ 2)
  have hrates : ∀ r ∈ rates, 0 ≤ r := by
    intro r hm
    obtain ⟨i, hi⟩ := (List.mem_ofFn' (fun i => (p i) ^ 2) r).mp hm
    rw [← hi]
    positivity
  change ∀ u : ℝ, 0 < u → gapRemainder order n p u = positiveRemainder rates order (u ^ 2)⁻¹
  induction order with
  | zero =>
    intro u hu
    rw [gapRemainder_zero n p hu, positiveRemainder, nodeFactor, reciprocalProduct]
    simp only [rates, List.map_ofFn, List.prod_ofFn, Function.comp_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu.ne'
    have hden : u ^ 2 + (p i) ^ 2 ≠ 0 := (by positivity : 0 < u ^ 2 + (p i) ^ 2).ne'
    field_simp [hu2, hden]
  | succ order ih =>
    have hdecay : Tendsto (fun u : ℝ => (u ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
    have hp : Tendsto (fun u : ℝ => positiveRemainder rates order (u ^ 2)⁻¹)
        atTop (𝓝 (positiveRemainder rates order 0)) := by
      have h := positiveRemainder_tendsto (rates.map (Function.const ℝ))
        (fun f => f 0) (fun f hf => ?_) (fun f hf => ?_) _ 0 hdecay le_rfl order
      · simpa [List.map_map, Function.comp_def, Function.const_def] using h
      · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hf
        exact tendsto_const_nhds
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hf
        exact hrates r hr
    have hm : gapMoment order n p = positiveRemainder rates order 0 :=
      tendsto_nhds_unique (gapRemainder_tendsto_gapMoment order n p)
        (hp.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu => (ih u hu).symm))
    intro u hu
    have hd := positiveRemainder_difference rates hrates (u ^ 2)⁻¹ (by positivity) order
    rw [← hm, ← ih u hu] at hd
    rw [← gapRemainder_adjacent order n p hu, hd]
    field_simp [hu.ne']

private theorem criticalKernel_integral {b v : ℝ} (hb : 0 < b) (hcrit : b * v = 1) :
    (4 / Real.pi) * (∫ u in Ioi (0 : ℝ), (1 + b * u ^ 2)⁻¹ *
        (1 + v * (u ^ 2)⁻¹)⁻¹) = (Real.sqrt b)⁻¹ := by
  let f := fun x : ℝ => profile x - profile x ^ 2
  have hroot := Real.sqrt_pos.2 hb
  have hval : (∫ x in Ioi (0 : ℝ), f x) = Real.pi / 4 := by
    have h1 : (∫ x in Ioi (0 : ℝ), profile x) = Real.pi / 2 := by
      simpa using profile_moment 0
    have h2 : (∫ x in Ioi (0 : ℝ), profile x ^ 2) = Real.pi / 4 := by
      have h := profile_moment 1
      norm_num [show Nat.centralBinom 1 = 2 by decide] at h
      linarith only [h]
    dsimp only [f]
    rw [integral_sub]
    · rw [h1, h2]
      ring
    · simpa only [zero_add, pow_one, IntegrableOn] using
        (profile_pow_integrable 0).integrableOn (s := Ioi (0 : ℝ))
    · exact (profile_pow_integrable 1).integrableOn
  have hkernel : (∫ u in Ioi (0 : ℝ), (1 + b * u ^ 2)⁻¹ *
        (1 + v * (u ^ 2)⁻¹)⁻¹) =
      ∫ u in Ioi (0 : ℝ), f (Real.sqrt b * u) := by
    apply integral_congr_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    have hu0 := mem_Ioi.mp hu
    have hsq : (Real.sqrt b * u) ^ 2 = b * u ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hb.le]
    have hv : v = b⁻¹ := eq_inv_of_mul_eq_one_right hcrit
    have harg : v * (u ^ 2)⁻¹ = (b * u ^ 2)⁻¹ := by
      rw [hv, mul_inv_rev, mul_comm]
    dsimp only [f, profile]
    rw [hsq, harg]
    have hx : 0 < b * u ^ 2 := mul_pos hb (sq_pos_of_pos hu0)
    field_simp [hx.ne', (by positivity : 0 < 1 + b * u ^ 2).ne',
      (by positivity : 0 < 1 + (b * u ^ 2)⁻¹).ne'] <;> ring
  rw [hkernel, integral_comp_mul_left_Ioi f 0 hroot, mul_zero, hval, smul_eq_mul]
  field_simp [Real.pi_ne_zero, hroot.ne']

private theorem reciprocalProduct_subcritical_pos {rates : List ℝ}
    (hr : ∀ r ∈ rates, r < 1) : 0 < reciprocalProduct rates (-1) := by
  apply List.prod_pos
  intro f hf
  obtain ⟨r, hm, rfl⟩ := List.mem_map.mp hf
  exact inv_pos.mpr (by linarith only [hr r hm])

private theorem higherRemainderMass_binomial_limit (m n : ℕ) {a : ℝ}
    (ha : 0 < a) (p : Fin (n + 1) → ℝ) {b v : ℝ} (hb : 0 < b) (hcrit : b * v = 1)
    (d g : ℕ) {depthTail gapTail : List ℝ}
    (hdepth : (depthRates m a).Perm (List.replicate (d + 1) b ++ depthTail))
    (hgap : (List.ofFn fun i => (p i) ^ 2).Perm (List.replicate (g + 1) v ++ gapTail))
    (hdt : ∀ r ∈ depthTail, 0 ≤ r ∧ r < b) (hgt : ∀ r ∈ gapTail, 0 ≤ r ∧ r < v) :
    Tendsto (fun k : ℕ => higherRemainderMass m k n a p /
        (binomialWeight d (n + k + 1) * binomialWeight g k)) atTop
      (𝓝 ((a ^ m)⁻¹ * b ^ (n + 1) *
        reciprocalProduct (depthTail.map (· / b)) (-1) *
        reciprocalProduct (gapTail.map (· / v)) (-1) / Real.sqrt b)) := by
  have hv : 0 < v := by
    rw [eq_inv_of_mul_eq_one_right hcrit]
    positivity
  have hb1 : 1 ≤ b := by
    have hmem : (1 : ℝ) ∈ depthRates m a := by simp [depthRates]
    rcases List.mem_append.mp (hdepth.mem_iff.mp hmem) with hmax | htail
    · exact (List.eq_of_mem_replicate hmax).le
    · exact (hdt 1 htail).2.le
  let pd := reciprocalProduct (depthTail.map (· / b)) (-1)
  let pg := reciprocalProduct (gapTail.map (· / v)) (-1)
  have hpd : 0 < pd := reciprocalProduct_subcritical_pos (by
    intro r hr
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
    exact (div_lt_one hb).mpr (hdt w hw).2)
  have hpg : 0 < pg := reciprocalProduct_subcritical_pos (by
    intro r hr
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
    exact (div_lt_one hv).mpr (hgt w hw).2)
  let c := (a ^ m)⁻¹ * b ^ (n + 1)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let w := fun k : ℕ => binomialWeight d (n + k + 1) * binomialWeight g k
  let f := fun (k : ℕ) (u : ℝ) =>
    (gapRemainder k n p u * depthRemainder m (n + k + 1) a (u ^ 2)) / w k
  let fd := fun (u : ℝ) (j : ℕ) =>
    positiveRemainder (depthRates m a) j (u ^ 2) / (b ^ j * binomialWeight d j)
  let fg := fun (u : ℝ) (k : ℕ) =>
    positiveRemainder (List.ofFn fun i => (p i) ^ 2) k (u ^ 2)⁻¹ /
      (v ^ k * binomialWeight g k)
  have heq (k : ℕ) (u : ℝ) (hu : 0 < u) :
      f k u = c * (fd u (n + k + 1) * fg u k) := by
    have hrate : b ^ (n + k + 1) * v ^ k = b ^ (n + 1) := by
      rw [show n + k + 1 = (n + 1) + k by omega, pow_add, mul_assoc, ← mul_pow, hcrit,
        one_pow, mul_one]
    have hw (degree j : ℕ) : binomialWeight degree j ≠ 0 :=
      (zero_lt_one.trans_le (binomialWeight_one_le degree j)).ne'
    dsimp only [f, fd, fg, c, w]
    rw [gapRemainder_eq_positiveRemainder k n p u hu, depthRemainder, div_mul_div_comm]
    have hden : b ^ (n + k + 1) * binomialWeight d (n + k + 1) *
        (v ^ k * binomialWeight g k) =
        b ^ (n + 1) * (binomialWeight d (n + k + 1) * binomialWeight g k) := by
      calc
        _ = (b ^ (n + k + 1) * v ^ k) *
            (binomialWeight d (n + k + 1) * binomialWeight g k) := by ring
        _ = _ := by rw [hrate]
    rw [hden]
    field_simp [hb.ne', hw]
  let target := fun u : ℝ => c * pd * pg * ((1 + b * u ^ 2)⁻¹ * (1 + v * (u ^ 2)⁻¹)⁻¹)
  have hDCT : Tendsto (fun k : ℕ => ∫ u in Ioi (0 : ℝ), f k u) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ), target u)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ => (c * pd * pg) * (1 + u ^ 2)⁻¹) ?_ ?_
      ((integrable_inv_one_add_sq.const_mul _).integrableOn) ?_
    · exact Eventually.of_forall fun k =>
        ((higherRemainder_integrable m k n ha p).div_const _).aestronglyMeasurable
    · refine Eventually.of_forall fun k => ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
      have hu0 := mem_Ioi.mp hu
      obtain ⟨hd0, hd1⟩ := (normalizedRemainder_limit_and_bound hb hdt d hdepth
        (u ^ 2) (sq_nonneg u)).2 (n + k + 1)
      obtain ⟨hg0, hg1⟩ := (normalizedRemainder_limit_and_bound hv hgt g hgap
        (u ^ 2)⁻¹ (by positivity)).2 k
      change 0 ≤ fd u (n + k + 1) at hd0
      change fd u (n + k + 1) ≤ pd / (1 + b * u ^ 2) at hd1
      change 0 ≤ fg u k at hg0
      change fg u k ≤ pg / (1 + v * (u ^ 2)⁻¹) at hg1
      have hd : fd u (n + k + 1) ≤ pd * (1 + u ^ 2)⁻¹ := by
        refine hd1.trans ?_
        rw [← div_eq_mul_inv]
        apply div_le_div_of_nonneg_left hpd.le (by positivity)
        gcongr
        exact le_mul_of_one_le_left (sq_nonneg u) hb1
      have hg : fg u k ≤ pg := hg1.trans
        (div_le_self hpg.le (le_add_of_nonneg_right (by positivity)))
      rw [heq k u hu0, Real.norm_of_nonneg (mul_nonneg hc (mul_nonneg hd0 hg0))]
      calc
        _ ≤ c * ((pd * (1 + u ^ 2)⁻¹) * pg) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hd hg hg0 (by positivity)) hc
        _ = _ := by ring
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
      have hd := (normalizedRemainder_limit_and_bound hb hdt d hdepth
        (u ^ 2) (sq_nonneg u)).1
      have hg := (normalizedRemainder_limit_and_bound hv hgt g hgap
        (u ^ 2)⁻¹ (by positivity)).1
      have hs : Tendsto (fun k : ℕ => n + k + 1) atTop atTop := by
        simpa only [add_assoc, add_comm n] using tendsto_add_atTop_nat (n + 1)
      have h := ((hd.comp hs).mul hg).const_mul c
      have ht := h.congr fun k => (heq k u (mem_Ioi.mp hu)).symm
      convert ht using 1
      apply congrArg nhds
      dsimp only [target, pd, pg]
      ring
  have hmass (k : ℕ) : (4 / Real.pi) * (∫ u in Ioi (0 : ℝ), f k u) =
      higherRemainderMass m k n a p / w k := by
    rw [higherRemainderMass]
    dsimp only [f]
    rw [integral_div]
    ring
  have hvalue : (4 / Real.pi) * (∫ u in Ioi (0 : ℝ), target u) =
      c * pd * pg / Real.sqrt b := by
    dsimp only [target]
    rw [integral_const_mul, mul_left_comm, criticalKernel_integral hb hcrit, div_eq_mul_inv]
  have h := hDCT.const_mul (4 / Real.pi)
  rw [hvalue] at h
  exact h.congr hmass

/-- The critical residual grows like a power whose degree is the total number of tied
maximal rates beyond the first maximal rate on each side. The same degree classifies
the adjacent-pair partial sums. -/
theorem finite_gap_series_critical_pairing (m n : ℕ) {a : ℝ}
    (ha : 0 < a) (p : Fin (n + 1) → ℝ) {b v : ℝ} (hb : 0 < b) (hcrit : b * v = 1)
    (d g : ℕ) {depthTail gapTail : List ℝ}
    (hdepth : (depthRates m a).Perm (List.replicate (d + 1) b ++ depthTail))
    (hgap : (List.ofFn fun i => (p i) ^ 2).Perm (List.replicate (g + 1) v ++ gapTail))
    (hdt : ∀ r ∈ depthTail, 0 ≤ r ∧ r < b) (hgt : ∀ r ∈ gapTail, 0 ≤ r ∧ r < v) :
    let A := fun k => higherRemainderMass m k n a p
    let T := finiteGapSeriesTerm m n a p
    let S := fun N => ∑ k ∈ Finset.range N, (T (2 * k) + T (2 * k + 1))
    let c := (a ^ m)⁻¹ * b ^ (n + 1) *
      reciprocalProduct (depthTail.map (· / b)) (-1) *
      reciprocalProduct (gapTail.map (· / v)) (-1) /
      (Real.sqrt b * (d.factorial : ℝ) * (g.factorial : ℝ))
    0 < c ∧
      Tendsto (fun k : ℕ => A k / (k : ℝ) ^ (d + g)) atTop (𝓝 c) ∧
      (d + g = 0 → Tendsto S atTop (𝓝 (A 0 - c))) ∧
      (0 < d + g → Tendsto S atTop atBot) := by
  dsimp only
  let A := fun k => higherRemainderMass m k n a p
  let T := finiteGapSeriesTerm m n a p
  let S := fun N => ∑ k ∈ Finset.range N, (T (2 * k) + T (2 * k + 1))
  let P := (a ^ m)⁻¹ * b ^ (n + 1) *
    reciprocalProduct (depthTail.map (· / b)) (-1) *
    reciprocalProduct (gapTail.map (· / v)) (-1)
  let c := P / (Real.sqrt b * (d.factorial : ℝ) * (g.factorial : ℝ))
  change 0 < c ∧ Tendsto (fun k : ℕ => A k / (k : ℝ) ^ (d + g)) atTop (𝓝 c) ∧
    (d + g = 0 → Tendsto S atTop (𝓝 (A 0 - c))) ∧ (0 < d + g → Tendsto S atTop atBot)
  have hv : 0 < v := by
    rw [eq_inv_of_mul_eq_one_right hcrit]
    positivity
  have htail {rmax : ℝ} (hrmax : 0 < rmax) (tail : List ℝ)
      (ht : ∀ r ∈ tail, 0 ≤ r ∧ r < rmax) :
      0 < reciprocalProduct (tail.map (· / rmax)) (-1) := by
    apply reciprocalProduct_subcritical_pos
    intro r hr
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
    exact (div_lt_one hrmax).mpr (ht w hw).2
  have hc : 0 < c := by
    have hd := htail hb depthTail hdt
    have hg := htail hv gapTail hgt
    dsimp only [c, P]
    positivity
  have hchoose (degree shift : ℕ) :
      Tendsto (fun k : ℕ => binomialWeight degree (k + shift) / (k : ℝ) ^ degree)
        atTop (𝓝 ((degree.factorial : ℝ)⁻¹)) := by
    have h := ((isEquivalent_choose degree).comp_tendsto
      (tendsto_add_atTop_nat (shift + degree))).div
      (IsEquivalent.refl (u := fun k : ℕ => (k : ℝ) ^ degree))
    have hr : Tendsto (fun k : ℕ => (↑(k + (shift + degree)) : ℝ) / (k : ℝ))
        atTop (𝓝 1) := by
      have ht := (tendsto_const_div_atTop_nhds_zero_nat ((shift + degree : ℕ) : ℝ)).const_add 1
      rw [add_zero] at ht
      refine ht.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun k hk => ?_)
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      push_cast
      field_simp [hk0]
    have hpow := ((hr.pow degree).mul_const ((degree.factorial : ℝ)⁻¹))
    rw [one_pow, one_mul] at hpow
    have htarget : Tendsto
        (((fun j : ℕ => (j : ℝ) ^ degree / (degree.factorial : ℝ)) ∘
          fun k => k + (shift + degree)) / fun k : ℕ => (k : ℝ) ^ degree)
        atTop (𝓝 ((degree.factorial : ℝ)⁻¹)) := by
      refine hpow.congr fun k => ?_
      simp only [Pi.div_apply, Function.comp_apply, div_eq_mul_inv]
      ring
    refine (h.tendsto_nhds_iff.mpr htarget).congr fun k => ?_
    simp only [binomialWeight, Function.comp_apply, Pi.div_apply, Nat.add_assoc]
  have hd := hchoose d (n + 1)
  have hg := hchoose g 0
  have hB := higherRemainderMass_binomial_limit m n ha p hb hcrit d g hdepth hgap hdt hgt
  have h := (hB.mul hd).mul hg
  have hpow : Tendsto (fun k : ℕ => A k / (k : ℝ) ^ (d + g)) atTop (𝓝 c) := by
    have hc' : P / Real.sqrt b * (d.factorial : ℝ)⁻¹ * (g.factorial : ℝ)⁻¹ = c := by
      dsimp [c]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    change Tendsto _ _ (𝓝 (P / Real.sqrt b * (d.factorial : ℝ)⁻¹ * (g.factorial : ℝ)⁻¹)) at h
    rw [hc'] at h
    refine h.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun k hk => ?_)
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have hpos (degree order : ℕ) : binomialWeight degree order ≠ 0 :=
      (zero_lt_one.trans_le (binomialWeight_one_le degree order)).ne'
    dsimp only [A, Nat.add_zero]
    rw [show k + (n + 1) = n + k + 1 by omega, pow_add]
    field_simp [hk0, hpos]
  have htel (N : ℕ) : S N = A 0 - A N := by
    induction N with
    | zero => simp [S]
    | succ N ih =>
      have hpair : A N = (T (2 * N) + T (2 * N + 1)) + A (N + 1) := by
        have he : Equiv.natSumNatEquivNat (Sum.inl N) = 2 * N := by simp
        have ho : Equiv.natSumNatEquivNat (Sum.inr N) = 2 * N + 1 := by simp
        rw [← ho, ← he]
        simpa only [T, finiteGapSeriesTerm, Function.comp_apply, Equiv.symm_apply_apply,
          Sum.elim_inl, Sum.elim_inr, sub_eq_add_neg] using recurrence_pair m n ha p N
      change (∑ k ∈ Finset.range (N + 1), (T (2 * k) + T (2 * k + 1))) =
        A 0 - A (N + 1)
      rw [Finset.sum_range_succ, show (∑ k ∈ Finset.range N, _) = S N from rfl, ih]
      linarith only [hpair]
  refine ⟨hc, hpow, ?_, ?_⟩
  · intro hzero
    have hA : Tendsto A atTop (𝓝 c) := by simpa [hzero] using hpow
    exact (tendsto_const_nhds.sub hA).congr fun k => (htel k).symm
  · intro hpos
    have hnat : Tendsto (fun k : ℕ => (k : ℝ) ^ (d + g)) atTop atTop :=
      (tendsto_pow_atTop hpos.ne').comp tendsto_natCast_atTop_atTop
    have hA : Tendsto A atTop atTop := by
      apply tendsto_atTop_mono' atTop ?_ (hnat.const_mul_atTop (show 0 < c / 2 by positivity))
      filter_upwards [hpow.eventually_const_le (show c / 2 < c by linarith),
        eventually_gt_atTop (0 : ℕ)] with k hk hkpos
      have hk0 : 0 < (k : ℝ) ^ (d + g) := pow_pos (by exact_mod_cast hkpos) _
      exact (le_div_iff₀ hk0).mp hk
    refine tendsto_atBot.2 fun x => ?_
    filter_upwards [hA.eventually_ge_atTop (A 0 - x)] with k hk
    rw [htel]
    linarith

end D5.S3.Analytic.ShiftedXiPoisson.NymanCriticalPairing
