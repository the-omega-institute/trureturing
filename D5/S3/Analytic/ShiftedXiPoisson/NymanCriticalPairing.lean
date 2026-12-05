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
import Mathlib.Data.Nat.Choose.Sum

/-! # Remainders at the critical finite-gap radius -/

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanCriticalPairing

open NymanFiniteGapMovingDepth
open NymanHigherGapCorrections (gapMoment gapRemainder gapRemainder_adjacent gapRemainder_bounds
  gapRemainder_zero)
open NymanMultipleGapCompensation (nodeFactor)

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

private theorem positiveRemainder_unit (order : ℕ) (s : ℝ) :
    positiveRemainder [1] order s = (1 + s)⁻¹ := by
  induction order with
  | zero => simp [positiveRemainder, reciprocalProduct]
  | succ order ih => simp [positiveRemainder, ih]

private theorem positiveRemainder_two_units (order : ℕ) (s : ℝ) :
    positiveRemainder [1, 1] order s = (1 + s)⁻¹ ^ 2 + order * (1 + s)⁻¹ := by
  induction order with
  | zero => simp [positiveRemainder, reciprocalProduct, pow_two]
  | succ order ih =>
    simp only [positiveRemainder, positiveRemainder_unit, one_mul, ih, Nat.cast_succ]
    ring

private theorem positiveRemainder_double (order : ℕ) (r s : ℝ) :
    positiveRemainder [r, r] order s =
      r ^ order * ((1 + r * s)⁻¹ ^ 2 + order * (1 + r * s)⁻¹) := by
  simpa [positiveRemainder_two_units] using positiveRemainder_scale [1, 1] r s order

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

end D5.S3.Analytic.ShiftedXiPoisson.NymanCriticalPairing
