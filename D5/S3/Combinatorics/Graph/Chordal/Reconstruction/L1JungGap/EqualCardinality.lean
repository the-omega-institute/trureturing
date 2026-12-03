/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/L1JungGap/EqualCardinality
   generality: G
   mirror-B: none(waiver:covered-by-l1-jung-exact-and-cube-gap-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Balanced odd shores yield a Jung radius saving through the distance quadratic form. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.SignProjection
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Equal-cardinality contact families in real ell-one -/

namespace SimpleGraph.L1JungGap

open Finset LpHullGap

noncomputable section

private def cutIndicator {ι : Type*} [DecidableEq ι] (s : Finset ι) (i : ι) : ℝ :=
  if i ∈ s then 1 else 0

private def cutDistance {ι : Type*} [DecidableEq ι] (s : Finset ι) (i j : ι) : ℝ :=
  |cutIndicator s i - cutIndicator s j|

private theorem cutDistance_eq {ι : Type*} [DecidableEq ι] (s : Finset ι) (i j : ι) :
    cutDistance s i j = cutIndicator s i + cutIndicator s j -
      2 * cutIndicator s i * cutIndicator s j := by
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> norm_num [cutDistance, cutIndicator, hi, hj]

private theorem sign_cutDistance {ι : Type*} [DecidableEq ι] (s : Finset ι) (i j : ι) :
    1 - cubeSign (decide (i ∈ s)) * cubeSign (decide (j ∈ s)) = 2 * cutDistance s i j := by
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
    norm_num [cutDistance, cutIndicator, cubeSign, hi, hj]

private theorem sum_mul_cutIndicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (v : ι → ℝ) :
    ∑ i, v i * cutIndicator s i = ∑ i ∈ s, v i := by
  simp only [cutIndicator, mul_ite, mul_one, mul_zero, ← sum_filter]
  congr 1
  ext i
  simp

private theorem cut_quadratic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (v : ι → ℝ) :
    ∑ i, ∑ j, v i * v j * cutDistance s i j =
      2 * (∑ i, v i) * (∑ i ∈ s, v i) - 2 * (∑ i ∈ s, v i) ^ 2 := by
  let w (i : ι) := v i * cutIndicator s i
  have hw : ∑ i, w i = ∑ i ∈ s, v i := sum_mul_cutIndicator s v
  simp_rw [cutDistance_eq, show ∀ i j, v i * v j *
      (cutIndicator s i + cutIndicator s j - 2 * cutIndicator s i * cutIndicator s j) =
      w i * v j + v i * w j - 2 * (w i * w j) from fun i j => by dsimp [w]; ring]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, hw]
  ring

private theorem cut_total {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι) :
    ∑ i, ∑ j, cutDistance s i j = 2 * (s.card : ℝ) * ((Fintype.card ι : ℝ) - s.card) := by
  have h := cut_quadratic s (fun _ => 1)
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one, card_univ] at h
  rw [h]
  ring

private theorem sign_sum_on {ι : Type*} (s : Finset ι) (b : ι → Bool) :
    ∑ i ∈ s, cubeSign (b i) = 2 * ((s.filter fun i => b i = true).card : ℝ) - s.card := by
  simp only [cubeSign, show ∀ i, (if b i = true then (1 : ℝ) else -1) =
      (if b i = true then 2 else 0) - 1 from fun i => by cases b i <;> norm_num]
  simp only [sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  ring

private theorem abs_sign_sum_le_card {ι : Type*} (s : Finset ι) (b : ι → Bool) :
    |∑ i ∈ s, cubeSign (b i)| ≤ (s.card : ℝ) := by
  calc
    _ ≤ ∑ i ∈ s, |cubeSign (b i)| := abs_sum_le_sum_abs _ _
    _ = _ := by simp [abs_cubeSign]

private theorem abs_sign_sum_le_min {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (b : ι → Bool) (hb : ∑ i, cubeSign (b i) = 0) :
    |∑ i ∈ s, cubeSign (b i)| ≤ min (s.card : ℝ) ((Fintype.card ι : ℝ) - s.card) := by
  refine le_min (abs_sign_sum_le_card s b) ?_
  have hsum := sum_sdiff (s₁ := s) (s₂ := (univ : Finset ι))
    (f := fun i => cubeSign (b i)) (subset_univ s)
  rw [hb] at hsum
  have he : ∑ i ∈ s, cubeSign (b i) = -(∑ i ∈ univ \ s, cubeSign (b i)) := by linarith
  rw [he, abs_neg]
  have hc := abs_sign_sum_le_card (univ \ s) b
  rwa [card_sdiff_of_subset (subset_univ s), card_univ,
    Nat.cast_sub (card_le_univ s)] at hc

private theorem sign_sum_sq_ge_one_of_odd {ι : Type*} (s : Finset ι) (b : ι → Bool)
    (hs : Odd s.card) : 1 ≤ (∑ i ∈ s, cubeSign (b i)) ^ 2 := by
  let z : ℤ := 2 * ((s.filter fun i => b i = true).card : ℤ) - s.card
  have hz : z ≠ 0 := by
    obtain ⟨m, hm⟩ := hs
    dsimp [z]
    omega
  have hcast : (z : ℝ) = ∑ i ∈ s, cubeSign (b i) := by
    rw [sign_sum_on]
    push_cast [z]
    rfl
  rw [← hcast]
  have hsign : z ≤ -1 ∨ 1 ≤ z := by omega
  rcases hsign with hs | hs
  · have hr : (z : ℝ) ≤ -1 := by exact_mod_cast hs
    nlinarith
  · have hr : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hs
    nlinarith

private theorem sum_prefix_diff (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ range m, (f (k + 1) - f k) = f m - f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    ring

private def cutShore {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (e : ι ≃ Fin n) (k : Fin n) : Finset ι :=
  univ.filter fun i => k ≤ e i

private theorem cutShore_card {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (e : ι ≃ Fin n) (k : Fin n) :
    (cutShore e k).card = n - k.val := by
  rw [← Fin.card_Ici]
  apply card_bij (fun i _ => e i)
  · intro i hi
    simpa [cutShore] using hi
  · intro i hi j hj he
    exact e.injective he
  · intro i hi
    refine ⟨e.symm i, ?_, by simp⟩
    simpa [cutShore] using hi

private theorem prefix_diff_on_cut {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (e : ι ≃ Fin n) (f : ℕ → ℝ) (i : ι) :
    ∑ k, (f (k.val + 1) - f k.val) * cutIndicator (cutShore e k) i =
      f ((e i).val + 1) - f 0 := by
  rw [← sum_prefix_diff]
  have heq (k : Fin n) : cutIndicator (cutShore e k) i =
      if k.val ≤ (e i).val then 1 else 0 := by
    simp [cutIndicator, cutShore]
  simp_rw [heq]
  rw [Fin.sum_univ_eq_sum_range (fun k => (f (k + 1) - f k) *
    (if k ≤ (e i).val then 1 else 0))]
  calc
    _ = ∑ k ∈ range ((e i).val + 1),
      (f (k + 1) - f k) * (if k ≤ (e i).val then 1 else 0) := by
      symm

      apply sum_subset (range_mono (e i).isLt)
      intro k hk hki
      simp only [mem_range, not_lt] at hki
      simp [show ¬k ≤ (e i).val by omega]
    _ = _ := by
      apply sum_congr rfl
      intro k hk
      rw [mem_range] at hk
      simp [show k ≤ (e i).val by omega]

private theorem abs_diff_of_sorted_prefix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (e : ι ≃ Fin n) (a : ι → ℝ) (f : ℕ → ℝ) (hm : Monotone (a ∘ e.symm))
    (hf : ∀ i : ι, f ((e i).val + 1) = a i) (i j : ι) :
    |a i - a j| = ∑ k, (f (k.val + 1) - f k.val) * cutDistance (cutShore e k) i j := by
  have forward (x y : ι) (hxy : e y ≤ e x) :
      |a x - a y| = ∑ k, (f (k.val + 1) - f k.val) * cutDistance (cutShore e k) x y := by
    have ha : a y ≤ a x := by simpa using hm hxy
    rw [abs_of_nonneg (sub_nonneg.mpr ha)]
    have hcut (k : Fin n) :
        cutDistance (cutShore e k) x y =
          cutIndicator (cutShore e k) x - cutIndicator (cutShore e k) y := by
      apply abs_of_nonneg
      by_cases hy : k ≤ e y
      · simp [cutIndicator, cutShore, hy, le_trans hy hxy]
      · simp only [cutIndicator, cutShore, mem_filter, mem_univ, true_and, hy, ite_false,
          sub_zero]
        exact ite_nonneg zero_le_one le_rfl
    simp_rw [hcut, mul_sub]
    rw [sum_sub_distrib, prefix_diff_on_cut, prefix_diff_on_cut, hf, hf]
    ring
  rcases le_total (e j) (e i) with h | h
  · exact forward i j h
  · rw [abs_sub_comm, forward j i h]
    apply sum_congr rfl
    intro k _
    unfold cutDistance
    rw [abs_sub_comm]

private theorem exists_ordered_cut_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (hn : Fintype.card ι = n) (a : ι → ℝ) :
    ∃ e : ι ≃ Fin n, ∃ g : Fin n → ℝ, ∃ a₀ : ℝ,
      (∀ k, 0 ≤ g k) ∧ (∀ i, a i = a₀ + ∑ k, g k * cutIndicator (cutShore e k) i) ∧
      ∀ i j, |a i - a j| = ∑ k, g k * cutDistance (cutShore e k) i j := by
  let e₀ : ι ≃ Fin n := Fintype.equivFinOfCardEq hn
  let e := e₀.trans (Tuple.sort (a ∘ e₀.symm)).symm
  have hm : Monotone (a ∘ e.symm) := by
    simpa only [e, Equiv.symm_trans, Equiv.symm_symm, Equiv.coe_trans, Function.comp_assoc]
      using Tuple.monotone_sort (a ∘ e₀.symm)
  let f (k : ℕ) : ℝ := if hk : k - 1 < n then a (e.symm ⟨k - 1, hk⟩) else 0
  let g (k : Fin n) : ℝ := f (k.val + 1) - f k.val
  have hf (i : ι) : f ((e i).val + 1) = a i := by simp [f, (e i).isLt]
  refine ⟨e, g, f 0, ?_, ?_, abs_diff_of_sorted_prefix e a f hm hf⟩
  · intro k
    have hkpre : k.val - 1 < n := lt_of_le_of_lt (Nat.sub_le ..) k.isLt
    have hkpost : k.val + 1 - 1 < n := by simp [k.isLt]
    simp only [g, f, dite_eq_left hkpost, dite_eq_left hkpre]
    exact sub_nonneg.mpr (hm (show (⟨k.val - 1, hkpre⟩ : Fin n) ≤ ⟨k.val + 1 - 1, hkpost⟩ from
      Nat.sub_le_sub_right (Nat.le_succ k.val) 1))
  · intro i
    rw [show (∑ k, g k * cutIndicator (cutShore e k) i) =
        f ((e i).val + 1) - f 0 from prefix_diff_on_cut e f i, hf]
    ring

private theorem cross_pair_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : ι → ι → ℝ) (hD : ∀ i j, D i j ≤ 1) (s : Finset ι) :
    ∑ i, ∑ j, cutDistance s i j * D i j ≤
      2 * (s.card : ℝ) * ((Fintype.card ι : ℝ) - s.card) := by
  calc
    _ ≤ ∑ i, ∑ j, cutDistance s i j := by
      apply sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have hn : 0 ≤ cutDistance s i j := abs_nonneg _
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hD i j) hn
    _ = _ := cut_total s

private theorem cut_sizes {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : ℕ} (e : ι ≃ Fin (2 * h)) (j : Fin (2 * h)) :
    ((cutShore e j).card : ℝ) = 2 * h - j.val ∧
      (Fintype.card ι : ℝ) - (cutShore e j).card = j.val := by
  have hcard : Fintype.card ι = 2 * h := by
    simpa using Fintype.card_congr e
  have hj : j.val ≤ 2 * h := j.isLt.le
  rw [cutShore_card, Nat.cast_sub hj, Nat.cast_mul, Nat.cast_ofNat, hcard,
    Nat.cast_mul, Nat.cast_ofNat]
  constructor
  · rfl
  · ring

private theorem sum_signed_prefix_le {ι : Type*} [Fintype ι] [DecidableEq ι] {h : ℕ}
    (e : ι ≃ Fin (2 * h)) (g : Fin (2 * h) → ℝ) (a : ι → ℝ) (a₀ : ℝ)
    (hg : ∀ k, 0 ≤ g k) (ha : ∀ i, a i = a₀ + ∑ k, g k * cutIndicator (cutShore e k) i)
    (b : ι → Bool) (hb : ∑ i, cubeSign (b i) = 0) :
    ∑ i, cubeSign (b i) * a i ≤ ∑ j, g j * min (2 * (h : ℝ) - j.val) j.val := by
  have he :
      ∑ i, cubeSign (b i) * a i = ∑ j, g j * (∑ i ∈ cutShore e j, cubeSign (b i)) := by
    simp only [ha, mul_add, sum_add_distrib, ← sum_mul _ _ a₀, hb, zero_mul, zero_add,
      mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← mul_sum]
    calc
      (∑ i, cubeSign (b i) * (g j * cutIndicator (cutShore e j) i)) =
          ∑ i, g j * (cubeSign (b i) * cutIndicator (cutShore e j) i) := by
        exact sum_congr rfl fun _ _ => by ring
      _ = g j * (∑ i ∈ cutShore e j, cubeSign (b i)) := by
        rw [← mul_sum, sum_mul_cutIndicator]
  rw [he]
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (hg j)
  have hm := abs_sign_sum_le_min (cutShore e j) b hb
  rw [(cut_sizes e j).2, (cut_sizes e j).1] at hm
  exact (le_abs_self _).trans hm

private theorem cut_count_bound {h : ℕ}
    (g : Fin (2 * h) → ℝ) (hg : ∀ j, 0 ≤ g j)
    (j₀ : Fin (2 * h)) (hj₀ : j₀.val = h) :
    ((h : ℝ) + 1) * (∑ j, g j * min (2 * (h : ℝ) - j.val) j.val) -
      (h : ℝ) * g j₀ ≤ ∑ j, g j * ((2 * (h : ℝ) - j.val) * j.val) := by
  have he (j : Fin (2 * h)) :
      ((h : ℝ) + 1) * (g j * min (2 * (h : ℝ) - j.val) j.val) -
          (if j = j₀ then (h : ℝ) * g j₀ else 0) ≤
        g j * ((2 * (h : ℝ) - j.val) * j.val) := by
    by_cases hj : j = j₀
    · subst j
      have hc : (j₀.val : ℝ) = h := by exact_mod_cast hj₀
      rw [ite_eq_left rfl, hc, show 2 * (h : ℝ) - h = h by ring, min_self]
      ring_nf
      exact le_rfl
    rw [ite_eq_right hj, sub_zero]
    have hj' : j.val ≠ h := fun he => hj (Fin.ext (he.trans hj₀.symm))
    have hjle : (j.val : ℝ) ≤ 2 * h := by exact_mod_cast j.isLt.le
    have hnum : ((h : ℝ) + 1) * min (2 * (h : ℝ) - j.val) j.val ≤

        (2 * (h : ℝ) - j.val) * j.val := by
      rcases lt_or_gt_of_ne hj' with hsmall | hlarge
      · have hsmall' : (j.val : ℝ) + 1 ≤ h := by exact_mod_cast hsmall
        have hjlow : (j.val : ℝ) ≤ 2 * (h : ℝ) - j.val := by linarith
        rw [min_eq_right hjlow]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · have hlarge' : (h : ℝ) + 1 ≤ j.val := by exact_mod_cast hlarge
        have hjhigh : 2 * (h : ℝ) - j.val ≤ j.val := by linarith
        rw [min_eq_left hjhigh, mul_comm ((h : ℝ) + 1)]
        exact mul_le_mul_of_nonneg_left hlarge' (by linarith)
    simpa only [mul_left_comm ((h : ℝ) + 1)] using mul_le_mul_of_nonneg_left hnum (hg j)
  have hh := sum_le_sum (s := univ) fun j _ => he j
  simpa only [sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true] using hh

private theorem sum_weighted_cut_expansion {ι κ η : Type*} [Fintype ι] [Fintype κ]
    [Fintype η] [DecidableEq ι] (S : κ → η → Finset ι) (g : κ → η → ℝ)
    (D : ι → ι → ℝ) (w : ι → ι → ℝ)
    (hD : ∀ i j, D i j = ∑ k, ∑ a, g k a * cutDistance (S k a) i j) :
    ∑ i, ∑ j, w i j * D i j =
      ∑ k, ∑ a, g k a * (∑ i, ∑ j, w i j * cutDistance (S k a) i j) := by
  simp_rw [hD, mul_sum]
  calc
    _ = ∑ i, ∑ k, ∑ a, ∑ j, w i j * (g k a * cutDistance (S k a) i j) := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [sum_comm]
    _ = ∑ k, ∑ a, ∑ i, ∑ j, w i j * (g k a * cutDistance (S k a) i j) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring

private theorem balanced_gap_mass {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h d : ℕ} (hh : Odd h) (hd : 0 < d) (j₀ : Fin (2 * h)) (hj₀ : j₀.val = h)
    (e : Fin d → (ι ≃ Fin (2 * h))) (g : Fin d → Fin (2 * h) → ℝ)
    (hg : ∀ k j, 0 ≤ g k j) (k₀ : Fin d) (hk₀ : ∀ k, g k j₀ ≤ g k₀ j₀) :
    let A := cutShore (e k₀) j₀
    let v (i : ι) := cubeSign (decide (i ∈ A))
    (1 + ((h : ℝ)^2 - 1) / d) * (∑ k, g k j₀) ≤
      ∑ k, ∑ j, g k j * (∑ i ∈ cutShore (e k) j, v i)^2 := by
  dsimp only
  let A := cutShore (e k₀) j₀
  let v (i : ι) := cubeSign (decide (i ∈ A))
  let P (k : Fin d) (j : Fin (2 * h)) := g k j * (∑ i ∈ cutShore (e k) j, v i)^2
  let W := ∑ k, g k j₀
  have hcard (k : Fin d) : (cutShore (e k) j₀).card = h := by
    rw [cutShore_card, hj₀]
    omega
  have hA : ∑ i ∈ A, v i = (h : ℝ) := by
    unfold v
    calc
      _ = ∑ _ ∈ A, (1 : ℝ) := by
        apply sum_congr rfl
        intro i hi
        simp [cubeSign, hi]
      _ = _ := by simp [A, hcard]
  have hle (k : Fin d) : g k j₀ ≤ P k j₀ := by
    have ho : Odd (cutShore (e k) j₀).card := by rwa [hcard]
    simpa only [P, mul_one] using
      mul_le_mul_of_nonneg_left (sign_sum_sq_ge_one_of_odd _ _ ho) (hg k j₀)
  have h₀ : P k₀ j₀ = g k₀ j₀ * (h : ℝ)^2 := by
    change g k₀ j₀ * (∑ i ∈ A, v i)^2 = _
    rw [hA]
  have hrest : W + (((h : ℝ)^2 - 1) * g k₀ j₀) ≤ ∑ k, P k j₀ := by
    have hsum := sum_le_sum (s := univ.erase k₀) fun k _ => hle k
    rw [← sum_erase_add _ _ (mem_univ k₀), h₀]
    dsimp only [W]
    rw [← sum_erase_add _ _ (mem_univ k₀)]
    nlinarith only [hsum]
  have hW : W ≤ (d : ℝ) * g k₀ j₀ := by
    have hb := sum_le_sum (s := univ) fun k _ => hk₀ k
    simpa [W, nsmul_eq_mul] using hb
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hh₁ : (1 : ℝ) ≤ h := by exact_mod_cast hh.pos
  have hfac : 0 ≤ (h : ℝ)^2 - 1 := by nlinarith
  calc
    _ = W + (((h : ℝ)^2 - 1) * (W / d)) := by dsimp only [W]; ring
    _ ≤ W + (((h : ℝ)^2 - 1) * g k₀ j₀) := by
      gcongr
      exact (div_le_iff₀ hdR).2 (by simpa only [mul_comm] using hW)
    _ ≤ ∑ k, P k j₀ := hrest
    _ ≤ ∑ k, ∑ j, P k j := by
      apply sum_le_sum
      intro k _
      exact single_le_sum (f := P k) (fun j _ => mul_nonneg (hg k j) (sq_nonneg _))
        (mem_univ j₀)

/-- The distance quadratic form gives the balanced-cut radius bound for odd shore cardinality. -/
theorem equal_cardinality_radius_bound {ι : Type*} [Fintype ι] {h d : ℕ} {R : ℝ}
    (hh : Odd h) (hd : 0 < d) (hc : 1 + ((h : ℝ)^2 - 1) / d ≤ h)
    (hcard : Fintype.card ι = 2 * h) (y : ι → CoordinateSpace 1 d)
    (sign : ι → Fin d → Bool) (hbal : ∀ k, (univ.filter (fun i => sign i k = true)).card = h)
    (hactive : ∀ i, signDot (sign i) (y i) = R) (hdiam : ∀ i j, ‖y i - y j‖ ≤ 1) :
    R ≤ (h : ℝ)^2 / ((h : ℝ)^2 + (1 + ((h : ℝ)^2 - 1) / d)) := by
  classical
  have hh₀ : 0 < h := hh.pos
  have hh₁ : (1 : ℝ) ≤ h := by exact_mod_cast hh₀
  have hhR : (0 : ℝ) < h := by positivity
  have hdR : (0 : ℝ) < d := by positivity
  let c : ℝ := 1 + ((h : ℝ)^2 - 1) / d
  have hc₀ : 0 < c := by
    dsimp [c]
    have h : 0 ≤ ((h : ℝ)^2 - 1) / d := div_nonneg (by nlinarith) hdR.le
    linarith
  let j₀ : Fin (2 * h) := ⟨h, by omega⟩
  choose e g a₀ hg ha hdiff using fun k : Fin d =>
    exists_ordered_cut_expansion hcard (fun i => y i k)
  let S (k : Fin d) (j : Fin (2 * h)) := cutShore (e k) j
  let D (i i' : ι) : ℝ := ‖y i - y i'‖
  let Φ := ∑ k, ∑ j : Fin (2 * h), g k j * min (2 * (h : ℝ) - j.val) j.val
  let T := ∑ k, ∑ j : Fin (2 * h), g k j * ((2 * (h : ℝ) - j.val) * j.val)
  let W := ∑ k, g k j₀
  have hD (i i' : ι) : D i i' = ∑ k, ∑ j, g k j * cutDistance (S k j) i i' := by
    dsimp only [D]
    rw [show ‖y i - y i'‖ = ∑ k, |(y i - y i') k| by
      simpa only [Real.rpow_one] using coordinate_norm_rpow (by norm_num : (0 : ℝ) < 1) (y i - y i')]
    simp only [PiLp.sub_apply]
    exact sum_congr rfl fun k _ => hdiff k i i'
  have hΦ : (2 * (h : ℝ)) * R ≤ Φ := by
    have hsum (k : Fin d) : ∑ i, cubeSign (sign i k) = 0 := by
      rw [sign_sum_on, hbal, card_univ, hcard]
      push_cast
      ring
    have hv := sum_le_sum (s := univ) fun k _ =>
      sum_signed_prefix_le (e k) (g k) (fun i => y i k) (a₀ k) (hg k) (ha k)

        (fun i => sign i k) (hsum k)
    rw [sum_comm] at hv
    change (∑ i, signDot (sign i) (y i)) ≤ Φ at hv
    simpa only [hactive, sum_const, nsmul_eq_mul, card_univ, hcard,
      Nat.cast_mul, Nat.cast_ofNat] using hv
  have hT : ((h : ℝ) + 1) * Φ - h * W ≤ T := by
    simpa only [Φ, T, W, sum_sub_distrib, ← mul_sum] using
      sum_le_sum (s := univ) (fun k _ =>
        cut_count_bound (g k) (hg k) j₀ rfl)
  have hW : (h : ℝ) * W ≤ Φ := by
    rw [mul_sum]
    apply sum_le_sum
    intro k _
    have hpoint (j : Fin (2 * h)) : 0 ≤
        g k j * min (2 * (h : ℝ) - j.val) j.val := by
      have hj : (j.val : ℝ) ≤ 2 * h := by exact_mod_cast j.isLt.le
      exact mul_nonneg (hg k j) (le_min (by linarith) (by positivity))
    have hb := single_le_sum (fun j _ => hpoint j) (mem_univ j₀)
    convert hb using 1
    change (h : ℝ) * g k j₀ = g k j₀ * min (2 * (h : ℝ) - h) h
    rw [show 2 * (h : ℝ) - h = h by ring, min_self, mul_comm]
  have hsumD : ∑ i, ∑ i', D i i' = 2 * T := by
    have he := sum_weighted_cut_expansion S g D (fun _ _ => 1) hD
    simp only [one_mul, cut_total] at he
    rw [he]
    dsimp only [T]
    simp only [mul_sum]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro j _
    rw [show (Fintype.card ι : ℝ) - (S k j).card = j.val from (cut_sizes (e k) j).2,
      show ((S k j).card : ℝ) = 2 * (h : ℝ) - j.val from (cut_sizes (e k) j).1]
    ring
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨k₀, _, hk₀⟩ := exists_max_image univ (fun k : Fin d => g k j₀) univ_nonempty
  let A : Finset ι := S k₀ j₀
  let v (i : ι) := cubeSign (decide (i ∈ A))
  let V := ∑ k, ∑ j, g k j * (∑ i ∈ S k j, v i)^2
  have hA : A.card = h := by
    change (cutShore (e k₀) j₀).card = h
    rw [cutShore_card, show j₀.val = h from rfl]
    omega
  have hv : ∑ i, v i = 0 := by
    dsimp only [v]
    rw [sign_sum_on, show univ.filter (fun i => decide (i ∈ A) = true) = A by ext i; simp,
      card_univ, hA, hcard]
    push_cast
    ring
  have hquadratic : ∑ i, ∑ i', v i * v i' * D i i' = -2 * V := by
    rw [sum_weighted_cut_expansion S g D (fun i j => v i * v j) hD]
    dsimp only [V]
    simp only [mul_sum]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro j _
    simp only [← mul_sum]
    rw [cut_quadratic, hv]
    ring
  have hcross := cross_pair_bound D hdiam A
  rw [hA, hcard] at hcross
  push_cast at hcross
  have hcross_eq :
      2 * (∑ i, ∑ i', cutDistance A i i' * D i i') =
        (∑ i, ∑ i', D i i') - (∑ i, ∑ i', v i * v i' * D i i') := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i' _
    rw [← mul_assoc, ← sign_cutDistance]
    dsimp only [v]
    ring
  rw [hsumD, hquadratic] at hcross_eq
  have hTV : T + V ≤ 2 * (h : ℝ)^2 := by nlinarith
  have hV : c * W ≤ V := by
    exact balanced_gap_mass hh hd j₀ rfl e g hg k₀ (fun k => hk₀ k (mem_univ k))
  apply (le_div_iff₀ (by positivity : 0 < (h : ℝ)^2 + c)).2
  have hTV' : T + c * W ≤ 2 * (h : ℝ)^2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hTV' hhR.le
  have hmulT := mul_le_mul_of_nonneg_left hT hhR.le
  have hone := mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hW)
  have hsumLE : ((h : ℝ)^2 + c) * Φ ≤ 2 * (h : ℝ)^3 := by nlinarith only [hmul, hmulT, hone]
  have hfinal := (mul_le_mul_of_nonneg_left hΦ (by positivity : 0 ≤ (h : ℝ)^2 + c)).trans hsumLE
  have hprod : (2 * (h : ℝ)) * (R * ((h : ℝ)^2 + c)) ≤ (2 * h) * (h : ℝ)^2 := by
    convert hfinal using 1 <;> ring
  exact le_of_mul_le_mul_left hprod (by positivity)

/-- In dimension `2h`, the balanced-cut bound saves at least `1/(4h^2)` over
the even-dimensional baseline before the unbalanced shores are considered. -/
theorem equal_cardinality_even_gap {h : ℕ} (hh : 5 ≤ h) :
    let x : ℝ := h
    let H := x ^ 2 - x - 1
    let c := 1 + (x ^ 2 - 1) / (2 * x)
    1 / (4 * x ^ 2) ≤ 1 - (x - 1) / (2 * H) - x ^ 2 / (x ^ 2 + c) := by
  dsimp only
  let x : ℝ := h
  let H := x ^ 2 - x - 1
  let c := 1 + (x ^ 2 - 1) / (2 * x)
  change 1 / (4 * x ^ 2) ≤ 1 - (x - 1) / (2 * H) - x ^ 2 / (x ^ 2 + c)
  have hx : 5 ≤ x := by
    dsimp only [x]
    exact_mod_cast hh
  have hx₀ : 0 < x := by linarith
  have hH : 0 < H := by
    dsimp [H]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) hx₀.le]
  have hHle : H ≤ x ^ 2 := by dsimp [H]; linarith
  have hc : c ≤ x := by
    dsimp [c]
    suffices (x ^ 2 - 1) / (2 * x) ≤ x - 1 by linarith
    apply (div_le_iff₀ (by positivity : 0 < 2 * x)).2
    nlinarith [sq_nonneg (x - 1)]
  have hc₀ : 0 < c := by
    dsimp [c]
    have h : 0 ≤ (x ^ 2 - 1) / (2 * x) := div_nonneg (by nlinarith) (by positivity)
    linarith
  have hden : 0 < x ^ 2 + c := by positivity
  let N := 3 * x ^ 2 * (x - 3) + x + 1
  have he :
      1 - (x - 1) / (2 * H) - x ^ 2 / (x ^ 2 + c) = N / (4 * x * H * (x ^ 2 + c)) := by
    have hc_def : 2 * x * c = 2 * x + (x ^ 2 - 1) := by
      dsimp [c]
      field_simp [hx₀.ne']
    have hnum :
        4 * x * H * (x ^ 2 + c) - (x - 1) * (2 * x * (x ^ 2 + c)) -
          x ^ 2 * (4 * x * H) = N := by
      dsimp [H, N]
      linear_combination (2 * x ^ 2 - 3 * x - 1) * hc_def
    apply (eq_div_iff (by positivity : 0 < 4 * x * H * (x ^ 2 + c)).ne').2
    have h1 : (x - 1) / (2 * H) * (4 * x * H * (x ^ 2 + c)) =
        (x - 1) * (2 * x * (x ^ 2 + c)) := by
      field_simp [hH.ne']
      ring
    have h2 : x ^ 2 / (x ^ 2 + c) * (4 * x * H * (x ^ 2 + c)) = x ^ 2 * (4 * x * H) := by
      field_simp [hden.ne']
    simpa only [sub_mul, one_mul, h1, h2] using hnum
  rw [he]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hbound : H * (x ^ 2 + c) ≤ x * N := by
    calc
      _ ≤ x ^ 2 * (x ^ 2 + x) := mul_le_mul hHle (add_le_add_right hc _) hden.le (sq_nonneg x)
      _ ≤ _ := by
        dsimp [N]
        nlinarith only [mul_nonneg (pow_nonneg hx₀.le 3) (show 0 ≤ 2 * x - 10 by linarith),
          sq_nonneg x, hx₀]

  have hp := mul_le_mul_of_nonneg_left hbound (show 0 ≤ 4 * x by positivity)
  convert hp using 1 <;> ring

end

end SimpleGraph.L1JungGap
