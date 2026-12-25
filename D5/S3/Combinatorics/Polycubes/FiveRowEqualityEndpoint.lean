/- GID: D5/S3/Combinatorics/Polycubes/FiveRowEqualityEndpoint
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/FiveRowEqualityEndpoint
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Signed integer moves away from the exceptional face preserve its exact rounding loss at a real maximum. -/
import D5.S3.Combinatorics.Polycubes.FiveRowEqualityCorner
import Mathlib.Logic.Equiv.Sum

/-! A weighted row sum controls the moves from the other endpoints of the box. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.FiveRowEqualityEndpoint

open Finset Set
open D5.S3.Combinatorics.Polycubes.FiveRowEqualityCorner (rowPattern motion bias)
open D5.S3.Combinatorics.Polycubes.FourRowVertex D5.S3.Combinatorics.Polycubes.ParityScoreRounding

abbrev Row := Fin 5 → ℤ
abbrev Pattern := Fin 5 → Bool

def column (s : Pattern) : Row := fun j => if s j then 1 else -1

private def weighted (v : Row) : ℤ := v 0 + v 1 + v 2 + 2 * v 3 + v 4

private def offset (x : Fin 4 → Fin 3) (i : Fin 4) : ℤ := (x i).val - (1 : ℤ)

private theorem classified :
    ∀ s : Pattern, weighted (column s) = 0 →
      ∃ x : Fin 4 → Fin 3, column s = motion (offset x 0) (offset x 1) (offset x 2) (offset x 3) := by
  decide

private theorem weighted_column_even (s : Pattern) : 2 ∣ weighted (column s) := by
  have h : ∀ s : Pattern, weighted (column s) % 2 = 0 := by decide
  exact Int.dvd_of_emod_eq_zero (h s)

private def move (s : ℕ × Pattern) : Row := fun j => (s.1 : ℤ) * column s.2 j

private def total : List (ℕ × Pattern) → Row
  | [] => 0
  | s :: rest => move s + total rest

private theorem weighted_add (v w : Row) : weighted (v + w) = weighted v + weighted w := by
  simp only [weighted, Pi.add_apply]
  ring

private theorem weighted_move (s : ℕ × Pattern) : weighted (move s) = (s.1 : ℤ) * weighted (column s.2) := by
  simp only [weighted, move]
  ring

private theorem weighted_motion (u a b c : ℤ) : weighted (motion u a b c) = 0 := by
  simp only [weighted, motion, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three]
  change (-u - a + b + c) + (-u + a - b + c) + (-u + a + b - c) +
    2 * (u - a - b - c) + (u + a + b + c) = 0
  ring

private theorem weighted_total_nonpos (ss : List (ℕ × Pattern))
    (h : ∀ s ∈ ss, weighted (column s.2) ≤ 0) : weighted (total ss) ≤ 0 := by
  induction ss with
  | nil => simp [total, weighted]
  | cons s ss ih =>
    rw [total, weighted_add, weighted_move]
    exact add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (h s (by simp)))
      (ih fun t ht => h t (by simp [ht]))

private theorem total_is_motion (ss : List (ℕ × Pattern))
    (h : ∀ s ∈ ss, weighted (column s.2) ≤ 0) (hz : -1 ≤ weighted (total ss)) :
    ∃ u a b c : ℤ, total ss = motion u a b c := by
  induction ss with
  | nil => exact ⟨0, 0, 0, 0, by funext j; fin_cases j <;> rfl⟩
  | cons s ss ih =>
    have hcol := h s (by simp)
    have hrest : ∀ t ∈ ss, weighted (column t.2) ≤ 0 := fun t ht => h t (by simp [ht])
    have hsum := weighted_total_nonpos ss hrest
    rw [total, weighted_add, weighted_move] at hz
    have hm : (s.1 : ℤ) * weighted (column s.2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) hcol
    have hzero : s.1 = 0 ∨ weighted (column s.2) = 0 := by
      by_contra! hn
      obtain ⟨q, hq⟩ := weighted_column_even s.2
      have hneg : weighted (column s.2) ≤ -2 := by omega
      have hprod := mul_le_mul_of_nonneg_left hneg (Int.natCast_nonneg s.1)
      omega
    have ht : -1 ≤ weighted (total ss) := by omega
    obtain ⟨u, a, b, c, hu⟩ := ih hrest ht
    rcases hzero with hzero | hzero
    · refine ⟨u, a, b, c, ?_⟩
      rw [total, hu]
      ext j
      simp [move, hzero]
    · obtain ⟨x, hx⟩ := classified s.2 hzero
      refine ⟨u + s.1 * offset x 0, a + s.1 * offset x 1, b + s.1 * offset x 2,
        c + s.1 * offset x 3, ?_⟩
      rw [total, hu]
      funext j
      simp only [Pi.add_apply]
      unfold move
      rw [hx]
      fin_cases j <;> simp [motion] <;> ring

private theorem no_endpoint_repair (ss : List (ℕ × Pattern)) (u a b c : ℤ)
    (h : ∀ s ∈ ss, weighted (column s.2) ≤ 0)
    (hf : ∀ j, 0 ≤ (motion u a b c + bias + total ss) j) : False := by
  have hw : 0 ≤ weighted (motion u a b c + bias + total ss) := by
    unfold weighted
    linarith [hf 0, hf 1, hf 2, hf 3, hf 4]
  have hb : weighted bias = 1 := by decide
  rw [weighted_add, weighted_add, weighted_motion, hb] at hw
  obtain ⟨u', a', b', c', he⟩ := total_is_motion ss h (by omega)
  rw [he] at hf
  have h₀ := hf 0
  have h₁ := hf 1
  have h₂ := hf 2
  have h₃ := hf 3
  have h₄ := hf 4
  simp only [Pi.add_apply] at h₀ h₁ h₂ h₃ h₄
  change 0 ≤ -u - a + b + c + 0 + (-u' - a' + b' + c') at h₀
  change 0 ≤ -u + a - b + c + 0 + (-u' + a' - b' + c') at h₁
  change 0 ≤ -u + a + b - c + 0 + (-u' + a' + b' - c') at h₂
  change 0 ≤ u - a - b - c + 1 + (u' - a' - b' - c') at h₃
  change 0 ≤ u + a + b + c - 1 + (u' + a' + b' + c') at h₄
  omega

private def realMotion (x : Fin 4 → ℝ) : Fin 5 → ℝ :=
  ![-x 0 - x 1 + x 2 + x 3, -x 0 + x 1 - x 2 + x 3, -x 0 + x 1 + x 2 - x 3,
    x 0 - x 1 - x 2 - x 3, x 0 + x 1 + x 2 + x 3]

private def realWeight (v : Fin 5 → ℝ) : ℝ := v 0 + v 1 + v 2 + 2 * v 3 + v 4

private noncomputable def correction (v : Fin 5 → ℝ) : Fin 4 → ℝ :=
  let t := realWeight v / 6
  let u := t - (v 3 + v 4) / 2
  let s := (v 3 - v 4) / 2
  ![u, (-u + s + v 0 - t) / 2, (-u + s + v 1 - t) / 2, (-u + s + v 2 - t) / 2]

private theorem equalizes (v : Fin 5 → ℝ) (j : Fin 5) :
    realMotion (correction v) j + v j = realWeight v / 6 := by
  fin_cases j <;> simp [realMotion, correction, realWeight] <;> ring

private theorem positive_endpoint_improves (l x h : Fin 4 → ℝ)
    (hl : ∀ i, l i < x i) (hh : ∀ i, x i < h i)
    (v : Fin 5 → ℝ) (hv : 0 < realWeight v) (width : ℝ) (hw : 0 < width) :
    ∃ step, 0 < step ∧ step ≤ width ∧ ∃ z : Fin 4 → ℝ,
      (∀ i, l i ≤ z i ∧ z i ≤ h i) ∧
      ∀ j, realMotion x j < realMotion z j + step * v j := by
  let budget (i : Fin 4) :=
    min (x i - l i) (h i - x i) / (|correction v i| + 1)
  have hb (i : Fin 4) : 0 < budget i :=
    div_pos (lt_min (sub_pos.mpr (hl i)) (sub_pos.mpr (hh i))) (by positivity)
  let b := Finset.univ.image budget
  have hn : b.Nonempty := ⟨budget 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let step := min width (b.min' hn)
  have hstep : 0 < step := by
    apply lt_min hw
    rcases Finset.mem_image.mp (Finset.min'_mem b hn) with ⟨i, _, he⟩
    rw [← he]
    exact hb i
  let z (i : Fin 4) := x i + step * correction v i
  refine ⟨step, hstep, min_le_left .., z, ?_, ?_⟩
  · intro i
    have hmin : step ≤ budget i :=
      (min_le_right ..).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have hlim := (le_div_iff₀ (show 0 < |correction v i| + 1 by positivity)).mp hmin
    have hbound : |step * correction v i| ≤ min (x i - l i) (h i - x i) := by
      rw [abs_mul, abs_of_pos hstep]
      linarith only [hlim, hstep]
    have hd := (abs_le.mp hbound)
    have h₀ := min_le_left (x i - l i) (h i - x i)
    have h₁ := min_le_right (x i - l i) (h i - x i)
    dsimp [z]
    constructor <;> linarith only [hd.1, hd.2, h₀, h₁]
  · intro j
    have hadd : realMotion z j = realMotion x j + step * realMotion (correction v) j := by
      fin_cases j <;> simp [realMotion, z] <;> ring
    rw [hadd, add_assoc, ← mul_add, equalizes]
    exact lt_add_of_pos_right _ (mul_pos hstep (by positivity))

private def realScore {m : ℕ} (columns : Fin m → Pattern)
    (x : Fin 4 → ℝ) (q : Fin m → ℝ) (j : Fin 5) : ℝ :=
  realMotion x j + (bias j : ℝ) + ∑ i, q i * (column (columns i) j : ℝ)

private def intScore {m : ℕ} (columns : Fin m → Pattern)
    (x : Fin 4 → ℤ) (q : Fin m → ℕ) (j : Fin 5) : ℤ :=
  motion (x 0) (x 1) (x 2) (x 3) j + bias j + ∑ i, (q i : ℤ) * column (columns i) j

private theorem realMotion_weight (x : Fin 4 → ℝ) : realWeight (realMotion x) = 0 := by
  simp [realWeight, realMotion]
  ring

private theorem weighted_realScore {m : ℕ} (columns : Fin m → Pattern)
    (x : Fin 4 → ℝ) (q : Fin m → ℝ) :
    realWeight (realScore columns x q) =
      1 + ∑ i, q i * (weighted (column (columns i)) : ℝ) := by
  have hmotion := realMotion_weight x
  have hbias : realWeight (fun j => bias j) = 1 := by
    norm_num [realWeight, bias, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
  have hsum :
      realWeight (fun j => ∑ i, q i * (column (columns i) j : ℝ)) =
        ∑ i, q i * (weighted (column (columns i)) : ℝ) := by
    simp only [realWeight, weighted, Int.cast_add, Int.cast_mul, Int.cast_ofNat, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    congr 1
    congr 1
    funext i
    ring
  unfold realScore
  unfold realWeight at *
  linarith only [hmotion, hbias, hsum]

private theorem total_map_apply {κ : Type*} (xs : List κ)
    (q : κ → ℕ) (cols : κ → Pattern) (j : Fin 5) :
    total (xs.map fun i => (q i, cols i)) j =
      (xs.map fun i => (q i : ℤ) * column (cols i) j).sum := by
  induction xs with
  | nil => rfl
  | cons i is ih => simp [total, move, ih]

private theorem normalized_real_optimum {m : ℕ} (columns : Fin m → Pattern)
    (hn : ∀ i, weighted (column (columns i)) ≤ 0) :
    (∀ (x : Fin 4 → ℝ) (q : Fin m → ℝ), (∀ i, 0 ≤ q i) → ∃ j, realScore columns x q j ≤ 1 / 6) ∧
      (∀ j, realScore columns (![1/6, 1/3, 1/3, 1/3]) (fun _ => 0) j = 1 / 6) := by
  constructor
  · intro x q hq
    by_contra! hall
    have ht := weighted_realScore columns x q
    have hsum : (∑ i, q i * (weighted (column (columns i)) : ℝ)) ≤ 0 := by
      exact sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hq i) (by exact_mod_cast hn i)
    unfold realWeight at ht
    linarith only [ht, hsum, hall 0, hall 1, hall 2, hall 3, hall 4]
  · intro j
    fin_cases j <;> simp [realScore, realMotion, bias] <;> norm_num

private theorem normalized_integer_optimum {m : ℕ} (columns : Fin m → Pattern)
    (hn : ∀ i, weighted (column (columns i)) ≤ 0) :
    (∀ (x : Fin 4 → ℤ) (q : Fin m → ℕ), ∃ j, intScore columns x q j ≤ -1) ∧
      (∀ j, -1 ≤ intScore columns (fun _ => 0) (fun _ => 0) j) := by
  constructor
  · intro x q
    by_contra! hall
    let steps := ((Finset.univ : Finset (Fin m)).toList).map fun i => (q i, columns i)
    apply no_endpoint_repair steps (x 0) (x 1) (x 2) (x 3)
    · intro s hs
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
      exact hn i
    · intro j
      change 0 ≤ motion (x 0) (x 1) (x 2) (x 3) j + bias j + total steps j
      rw [show total steps j = ∑ i, (q i : ℤ) * column (columns i) j by
        rw [total_map_apply]
        exact Finset.sum_map_toList _ _]
      have hj := hall j
      unfold intScore at hj
      omega
  · intro j
    fin_cases j <;> simp [intScore, motion, bias]

def basisCoeff (j : Fin 5) (i : Fin 4) : ℤ := if rowPattern j i then 1 else -1

private theorem rectangular_motion (x : Fin 4 → ℤ) (j : Fin 5) :
    ∑ i, basisCoeff j i * x i = motion (x 0) (x 1) (x 2) (x 3) j := by
  fin_cases j <;> simp [basisCoeff, rowPattern, Fin.sum_univ_four, motion] <;> ring

private theorem rectangular_real_motion (x : Fin 4 → ℝ) (j : Fin 5) :
    ∑ i, (basisCoeff j i : ℝ) * x i = realMotion x j := by
  fin_cases j <;> simp [basisCoeff, rowPattern, Fin.sum_univ_four, realMotion] <;> ring

private theorem exceptional_integer_affine_score {ι : Type*} [Fintype ι] {m : ℕ}
    (axes : Fin 4 ⊕ Fin m ≃ ι) (a : Fin 5 → ι → ℤ)
    (c : Fin 5 → ℤ) (anchor direction : ι → ℤ) (columns : Fin m → Pattern) (scoreFloor : ℤ)
    (hRows : ∀ j i, a j (axes (Sum.inl i)) * direction (axes (Sum.inl i)) = basisCoeff j i)
    (hCols : ∀ j k, a j (axes (Sum.inr k)) * direction (axes (Sum.inr k)) = column (columns k) j)
    (hBias : ∀ j, c j + ∑ i, a j i * anchor i = scoreFloor + bias j)
    (x : Fin 4 → ℤ) (q : Fin m → ℕ) (j : Fin 5) :
    c j + (∑ i, a j i * (anchor i + direction i * Sum.elim x (fun k => (q k : ℤ)) (axes.symm i))) =
      scoreFloor + intScore columns x q j := by
  simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← add_assoc, hBias]
  rw [← axes.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hRows, hCols]
  rw [rectangular_motion]
  unfold intScore
  have hc : ∑ k, column (columns k) j * (q k : ℤ) = ∑ k, (q k : ℤ) * column (columns k) j :=
    sum_congr rfl fun k _ => mul_comm _ _
  rw [hc]
  ring

private theorem exceptional_real_affine_score {ι : Type*} [Fintype ι] {m : ℕ}
    (axes : Fin 4 ⊕ Fin m ≃ ι) (a : Fin 5 → ι → ℤ)
    (c : Fin 5 → ℤ) (anchor direction : ι → ℤ) (columns : Fin m → Pattern) (scoreFloor : ℤ)
    (hRows : ∀ j i, a j (axes (Sum.inl i)) * direction (axes (Sum.inl i)) = basisCoeff j i)
    (hCols : ∀ j k, a j (axes (Sum.inr k)) * direction (axes (Sum.inr k)) = column (columns k) j)
    (hBias : ∀ j, c j + ∑ i, a j i * anchor i = scoreFloor + bias j)
    (x : Fin 4 → ℝ) (q : Fin m → ℝ) (j : Fin 5) :
    (c j : ℝ) + (∑ i, (a j i : ℝ) *
      ((anchor i : ℝ) + (direction i : ℝ) * Sum.elim x q (axes.symm i))) =
      (scoreFloor : ℝ) + realScore columns x q j := by
  have hb : (c j : ℝ) + ∑ i, (a j i : ℝ) * (anchor i : ℝ) = (scoreFloor : ℝ) + (bias j : ℝ) := by
    exact_mod_cast hBias j
  have hr (i : Fin 4) :
    (a j (axes (Sum.inl i)) : ℝ) * (direction (axes (Sum.inl i)) : ℝ) = basisCoeff j i := by
    exact_mod_cast hRows j i
  have hc (k : Fin m) :
    (a j (axes (Sum.inr k)) : ℝ) * (direction (axes (Sum.inr k)) : ℝ) = column (columns k) j := by
    exact_mod_cast hCols j k
  simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← add_assoc, hb]
  rw [← axes.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hr, hc]
  rw [rectangular_real_motion]
  unfold realScore
  have he : ∑ k, (column (columns k) j : ℝ) * q k = ∑ k, q k * (column (columns k) j : ℝ) :=
    sum_congr rfl fun k _ => mul_comm _ _
  rw [he]
  ring

private theorem sharp_grid_from_affine_normal_form {ι : Type*} [Fintype ι] {m : ℕ}
    (a : Fin 5 → ι → ℤ) (c : Fin 5 → ℤ) (anchor direction : ι → ℤ)
    (axes : Fin 4 ⊕ Fin m ≃ ι) (columns : Fin m → Pattern) (originalOffset scoreFloor grid : ℤ)
    (hRows : ∀ j i, a j (axes (Sum.inl i)) * direction (axes (Sum.inl i)) = basisCoeff j i)
    (hCols : ∀ j k, a j (axes (Sum.inr k)) * direction (axes (Sum.inr k)) = column (columns k) j)
    (hBias : ∀ j, c j + ∑ i, a j i * anchor i = scoreFloor + bias j)
    (hn : ∀ i, weighted (column (columns i)) ≤ 0) (Q : (Fin 4 → ℤ) → (Fin m → ℕ) → Prop)
    (hZero : Q (fun _ => 0) (fun _ => 0))
    (testScore : ∀ p : ℤ, p ≤ grid ↔ ∃ x q, Q x q ∧ ∀ j,
      p ≤ originalOffset + 2 * (c j + ∑ i, a j i *
        (anchor i + direction i * Sum.elim x (fun k => (q k : ℤ)) (axes.symm i)))) :
    grid = originalOffset + 2 * (scoreFloor - 1) := by
  have hnorm := normalized_integer_optimum columns hn
  obtain ⟨x, q, _, hgrid⟩ := (testScore grid).mp le_rfl
  obtain ⟨j, hj⟩ := hnorm.1 x q
  have hRow := hgrid j
  rw [exceptional_integer_affine_score axes a c anchor direction columns scoreFloor
    hRows hCols hBias x q j] at hRow
  apply le_antisymm (by omega)
  apply (testScore _).mpr
  refine ⟨fun _ => 0, fun _ => 0, hZero, fun j => ?_⟩
  rw [exceptional_integer_affine_score axes a c anchor direction columns scoreFloor
    hRows hCols hBias]
  have h := hnorm.2 j
  omega

private theorem sharp_real_from_affine_normal_form {ι : Type*} [Fintype ι] {m : ℕ}
    (a : Fin 5 → ι → ℤ) (c : Fin 5 → ℤ) (anchor direction : ι → ℤ)
    (axes : Fin 4 ⊕ Fin m ≃ ι) (columns : Fin m → Pattern)
    (originalOffset scoreFloor : ℤ) (optimalScore : ℝ)
    (hRows : ∀ j i, a j (axes (Sum.inl i)) * direction (axes (Sum.inl i)) = basisCoeff j i)
    (hCols : ∀ j k, a j (axes (Sum.inr k)) * direction (axes (Sum.inr k)) = column (columns k) j)
    (hBias : ∀ j, c j + ∑ i, a j i * anchor i = scoreFloor + bias j)
    (hn : ∀ i, weighted (column (columns i)) ≤ 0) (Q : (Fin 4 → ℝ) → (Fin m → ℝ) → Prop)
    (hNonnegative : ∀ x q, Q x q → ∀ i, 0 ≤ q i)
    (hVertex : Q (![1/6, 1/3, 1/3, 1/3]) (fun _ => 0))
    (testScore : ∀ p : ℝ, p ≤ optimalScore ↔ ∃ x q, Q x q ∧ ∀ j,
      p ≤ (originalOffset : ℝ) + 2 * ((c j : ℝ) + ∑ i, (a j i : ℝ) *
        ((anchor i : ℝ) + (direction i : ℝ) * Sum.elim x q (axes.symm i)))) :
    optimalScore = (originalOffset : ℝ) + 2 * ((scoreFloor : ℝ) + 1 / 6) := by
  have hnorm := normalized_real_optimum columns hn
  obtain ⟨x, q, hx, hgrid⟩ := (testScore optimalScore).mp le_rfl
  obtain ⟨j, hj⟩ := hnorm.1 x q (hNonnegative x q hx)
  have hRow := hgrid j
  rw [exceptional_real_affine_score axes a c anchor direction columns scoreFloor
    hRows hCols hBias x q j] at hRow
  apply le_antisymm (by linarith only [hRow, hj])
  apply (testScore _).mpr
  refine ⟨![1/6, 1/3, 1/3, 1/3], fun _ => 0, hVertex, fun j => ?_⟩
  rw [exceptional_real_affine_score axes a c anchor direction columns scoreFloor
    hRows hCols hBias, hnorm.2 j]

noncomputable def fractionalPoint : Fin 4 → ℝ := ![1 / 6, 1 / 3, 1 / 3, 1 / 3]

private theorem offsets_of_tight_face (offset : Fin 5 → ℤ) (score : ℝ)
    (h : ∀ j, realMotion fractionalPoint j + offset j = score) :
    ∃ floor : ℤ, score = (floor : ℝ) + 1 / 6 ∧
      ∀ j, offset j = floor + bias j := by
  have hmodel (j : Fin 5) : realMotion fractionalPoint j + (bias j : ℝ) = 1 / 6 := by
    simpa [realScore, fractionalPoint] using
      (normalized_real_optimum (fun i : Fin 0 => i.elim0) (fun i => i.elim0)).2 j
  have hfloor : score = (offset 0 : ℝ) + 1 / 6 := by
    have hb : bias 0 = 0 := rfl
    have hh := hmodel 0
    rw [hb] at hh
    linarith only [h 0, hh]
  refine ⟨offset 0, hfloor, fun j => ?_⟩
  exact_mod_cast (show (offset j : ℝ) = (offset 0 : ℝ) + (bias j : ℝ) by
    linarith only [h j, hmodel j, hfloor])

noncomputable def nearUpper (x : ℝ) : Bool := decide (1 / 2 ≤ Int.fract x)

private noncomputable def nearestAnchor (x : ℝ) : ℤ := ⌊x⌋ + if nearUpper x then 1 else 0

noncomputable def directionToFraction (x : ℝ) : ℤ := if nearUpper x then -1 else 1

noncomputable def nearestDistance (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)

private theorem reconstruct_fraction (x : ℝ) :
    (nearestAnchor x : ℝ) + (directionToFraction x : ℝ) * nearestDistance x = x := by
  unfold nearestAnchor directionToFraction nearestDistance nearUpper
  have hf : Int.fract x = x - (⌊x⌋ : ℝ) := rfl
  by_cases hx : 1 / 2 ≤ Int.fract x
  · have hm : 1 - Int.fract x ≤ Int.fract x := by linarith only [hx]
    simp only [decide_eq_true hx, ite_true, min_eq_right hm, Int.cast_neg, Int.cast_add,
      Int.cast_one]
    linarith only [hf]
  · have hm : Int.fract x ≤ 1 - Int.fract x := by linarith only [lt_of_not_ge hx]
    simp only [decide_eq_false hx, Bool.false_eq_true, ite_false, min_eq_left hm,
      Int.cast_one, Int.add_zero]
    linarith only [hf]

private theorem unit_interval_lifts (x : ℝ) (l u : ℤ) (hx : (⌊x⌋ : ℝ) < x)
    (hl : (l : ℝ) ≤ x) (hu : x ≤ (u : ℝ)) (v : ℝ) (hv : 0 ≤ v ∧ v ≤ 1) :
    (l : ℝ) ≤ (nearestAnchor x : ℝ) + (directionToFraction x : ℝ) * v ∧
      (nearestAnchor x : ℝ) + (directionToFraction x : ℝ) * v ≤ (u : ℝ) := by
  have hl' : (l : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast Int.le_floor.mpr hl
  have hu' : (⌊x⌋ : ℝ) + 1 ≤ (u : ℝ) := by
    have hh : ⌊x⌋ < u := by exact_mod_cast hx.trans_le hu
    exact_mod_cast (show ⌊x⌋ + 1 ≤ u from by omega)
  unfold nearestAnchor directionToFraction
  cases nearUpper x
  · simp only [Bool.false_eq_true, ite_false, Int.add_zero, Int.cast_one]
    constructor <;> linarith only [hl', hu', hv.1, hv.2]
  · simp only [ite_true, Int.cast_neg, Int.cast_one, Int.cast_add]
    constructor <;> linarith only [hl', hu', hv.1, hv.2]

private noncomputable def boxAnchor (x : ℝ) : ℤ :=
  if (⌊x⌋ : ℝ) < x then nearestAnchor x else ⌊x⌋

noncomputable def boxDirection (l : ℤ) (x : ℝ) : ℤ :=
  if (⌊x⌋ : ℝ) < x then directionToFraction x else if ⌊x⌋ = l then 1 else -1

/-- The direction of the box coordinate chart is a sign. -/
theorem boxDirection_sign (l : ℤ) (x : ℝ) : boxDirection l x = 1 ∨ boxDirection l x = -1 := by
  unfold boxDirection directionToFraction
  split <;> split <;> simp

private theorem reconstruct_box_coordinate (l : ℤ) (x : ℝ) :
    (boxAnchor x : ℝ) + (boxDirection l x : ℝ) *
      (if (⌊x⌋ : ℝ) < x then nearestDistance x else 0) = x := by
  by_cases hf : (⌊x⌋ : ℝ) < x
  · simpa only [boxAnchor, boxDirection, ite_eq_left hf] using reconstruct_fraction x
  · have hEq : (⌊x⌋ : ℝ) = x := le_antisymm (Int.floor_le x) (le_of_not_gt hf)
    simp only [boxAnchor, boxDirection, ite_eq_right hf, mul_zero, add_zero]
    exact hEq

private theorem box_fractional_displacement_legal (l u : ℤ) (x : ℝ) (hf : (⌊x⌋ : ℝ) < x)
    (hl : (l : ℝ) ≤ x) (hu : x ≤ (u : ℝ)) (q : ℝ) (hq : 0 ≤ q ∧ q ≤ 1) :
    (l : ℝ) ≤ (boxAnchor x : ℝ) + (boxDirection l x : ℝ) * q ∧
      (boxAnchor x : ℝ) + (boxDirection l x : ℝ) * q ≤ (u : ℝ) := by
  simpa only [boxAnchor, boxDirection, ite_eq_left hf] using unit_interval_lifts x l u hf hl hu q hq

private theorem endpoint_displacement_legal (l u : ℤ) (x : ℝ) (hf : ¬ (⌊x⌋ : ℝ) < x)
    (h : x = (l : ℝ) ∨ x = (u : ℝ)) (q : ℝ) :
    ((l : ℝ) ≤ (boxAnchor x : ℝ) + (boxDirection l x : ℝ) * q ∧
      (boxAnchor x : ℝ) + (boxDirection l x : ℝ) * q ≤ (u : ℝ)) ↔
    (0 ≤ q ∧ q ≤ (u : ℝ) - l) := by
  have hFloor : (⌊x⌋ : ℝ) = x := le_antisymm (Int.floor_le x) (le_of_not_gt hf)
  by_cases he : ⌊x⌋ = l
  · simp only [boxAnchor, boxDirection, ite_eq_right hf, ite_eq_left he]
    simp only [he, Int.cast_one, one_mul]
    constructor <;> intro hh <;> constructor <;> linarith only [hh.1, hh.2]
  · have hx : x = (u : ℝ) := h.resolve_left fun hx => he (by exact_mod_cast hFloor.trans hx)
    have hfu : ⌊x⌋ = u := by exact_mod_cast hFloor.trans hx
    simp only [boxAnchor, boxDirection, ite_eq_right hf, ite_eq_right he]
    simp only [Int.cast_neg, Int.cast_one, hfu, neg_mul, one_mul]
    constructor <;> intro hh <;> constructor <;> linarith only [hh.1, hh.2]

private noncomputable def coordinateChart {ι : Type*} {m : ℕ}
    (axes : Fin 4 ⊕ Fin m ≃ ι) (l : ι → ℤ) (vertex : ι → ℝ)
    (v : Fin 4 → ℝ) (q : Fin m → ℝ) (i : ι) : ℝ :=
  (boxAnchor (vertex i) : ℝ) + (boxDirection (l i) (vertex i) : ℝ) * Sum.elim v q (axes.symm i)

private theorem chart_legal {ι : Type*} {m : ℕ} (axes : Fin 4 ⊕ Fin m ≃ ι)
    (l u : ι → ℤ) (vertex : ι → ℝ)
    (hv : ∀ i, (l i : ℝ) ≤ vertex i ∧ vertex i ≤ (u i : ℝ))
    (hFrac : ∀ i, (⌊vertex (axes (Sum.inl i))⌋ : ℝ) < vertex (axes (Sum.inl i)))
    (hInt : ∀ i, ¬ (⌊vertex (axes (Sum.inr i))⌋ : ℝ) < vertex (axes (Sum.inr i)))
    (hEndpoint : ∀ i, vertex (axes (Sum.inr i)) = (l (axes (Sum.inr i)) : ℝ) ∨
      vertex (axes (Sum.inr i)) = (u (axes (Sum.inr i)) : ℝ))
    (v : Fin 4 → ℝ) (q : Fin m → ℝ)
    (hlv : ∀ i, 0 ≤ v i ∧ v i ≤ 1)
    (hlq : ∀ i, 0 ≤ q i ∧ q i ≤ (u (axes (Sum.inr i)) : ℝ) - l (axes (Sum.inr i))) :
    ∀ i, (l i : ℝ) ≤ coordinateChart axes l vertex v q i ∧
      coordinateChart axes l vertex v q i ≤ (u i : ℝ) := by
  intro i
  obtain ⟨i, rfl⟩ := axes.surjective i
  rcases i with j | j
  · have hb := hv (axes (Sum.inl j))
    simpa only [coordinateChart, Equiv.symm_apply_apply, Sum.elim_inl] using
      box_fractional_displacement_legal _ _ _ (hFrac j) hb.1 hb.2 _ (hlv j)
  · simpa only [coordinateChart, Equiv.symm_apply_apply, Sum.elim_inr] using
      (endpoint_displacement_legal _ _ _ (hInt j) (hEndpoint j) _).mpr (hlq j)

private theorem vertex_chart {ι : Type*} {m : ℕ} (axes : Fin 4 ⊕ Fin m ≃ ι)
    (l : ι → ℤ) (vertex : ι → ℝ)
    (hFrac : ∀ i, (⌊vertex (axes (Sum.inl i))⌋ : ℝ) < vertex (axes (Sum.inl i)))
    (hInt : ∀ i, ¬ (⌊vertex (axes (Sum.inr i))⌋ : ℝ) < vertex (axes (Sum.inr i))) :
    coordinateChart axes l vertex (fun i => nearestDistance (vertex (axes (Sum.inl i)))) (fun _ => 0) = vertex := by
  funext i
  obtain ⟨i, rfl⟩ := axes.surjective i
  rcases i with j | j
  · simpa only [coordinateChart, Equiv.symm_apply_apply, Sum.elim_inl, ite_eq_left (hFrac j)] using
      reconstruct_box_coordinate (l (axes (Sum.inl j))) (vertex (axes (Sum.inl j)))
  · simpa only [coordinateChart, Equiv.symm_apply_apply, Sum.elim_inr, ite_eq_right (hInt j)] using
      reconstruct_box_coordinate (l (axes (Sum.inr j))) (vertex (axes (Sum.inr j)))

private theorem reconstruct_lattice_point {ι : Type*} {m : ℕ}
    (axes : Fin 4 ⊕ Fin m ≃ ι) (anchor dir w : ι → ℤ)
    (hsign : ∀ i, dir i = 1 ∨ dir i = -1)
    (hin : ∀ k, 0 ≤ dir (axes (Sum.inr k)) * (w (axes (Sum.inr k)) - anchor (axes (Sum.inr k)))) :
    ∃ (v : Fin 4 → ℤ) (q : Fin m → ℕ), ∀ i,
      anchor i + dir i * Sum.elim v (fun k => (q k : ℤ)) (axes.symm i) = w i := by
  let displacement (i : ι) := dir i * (w i - anchor i)
  refine ⟨fun j => displacement (axes (Sum.inl j)),
    fun k => (displacement (axes (Sum.inr k))).toNat, fun i => ?_⟩
  have translate : anchor i + dir i * displacement i = w i := by
    rcases hsign i with h | h <;> simp [displacement, h]
  rw [← translate]
  congr 1
  congr 1
  cases h : axes.symm i with
  | inl j => simpa [Sum.elim_inl] using congrArg displacement ((Equiv.eq_symm_apply axes).1 h.symm)
  | inr k =>
    have he : axes (Sum.inr k) = i := (Equiv.eq_symm_apply axes).1 h.symm
    change (↑(displacement (axes (Sum.inr k))).toNat : ℤ) = displacement i
    rw [Int.toNat_of_nonneg (hin k), he]

private theorem reconstruct_real_point {ι : Type*} {m : ℕ}
    (axes : Fin 4 ⊕ Fin m ≃ ι) (anchor dir : ι → ℤ) (w : ι → ℝ)
    (hsign : ∀ i, dir i = 1 ∨ dir i = -1) :
    ∃ (v : Fin 4 → ℝ) (q : Fin m → ℝ),
      (∀ k, q k = (dir (axes (Sum.inr k)) : ℝ) * (w (axes (Sum.inr k)) - (anchor (axes (Sum.inr k)) : ℝ))) ∧
      ∀ i, (anchor i : ℝ) + (dir i : ℝ) * Sum.elim v q (axes.symm i) = w i := by
  let displacement (i : ι) := (dir i : ℝ) * (w i - (anchor i : ℝ))
  refine ⟨fun j => displacement (axes (Sum.inl j)), fun k => displacement (axes (Sum.inr k)),
    fun _ => rfl, fun i => ?_⟩
  have translate : (anchor i : ℝ) + (dir i : ℝ) * displacement i = w i := by
    rcases hsign i with h | h <;> simp [displacement, h]
  rw [← translate]
  congr 1
  congr 1
  cases h : axes.symm i with
  | inl j => exact congrArg displacement ((Equiv.eq_symm_apply axes).1 h.symm)
  | inr k => exact congrArg displacement ((Equiv.eq_symm_apply axes).1 h.symm)

private theorem optimal_face_inward_columns_nonpositive {m : ℕ} (columns : Fin m → Pattern)
    (width : Fin m → ℝ) (hw : ∀ i, 0 < width i)
    (hOpt : ∀ x : Fin 4 → ℝ, ∀ q : Fin m → ℝ,
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) → (∀ k, 0 ≤ q k ∧ q k ≤ width k) →
      ∃ j, realScore columns x q j ≤ 1 / 6) :
    ∀ k, weighted (column (columns k)) ≤ 0 := by
  intro k
  by_contra! h
  let v (j : Fin 5) := (column (columns k) j : ℝ)
  have hc : (0 : ℝ) < (weighted (column (columns k)) : ℝ) := by exact_mod_cast h
  have hv : 0 < realWeight v := by
    simpa [v, realWeight, weighted] using hc
  let x : Fin 4 → ℝ := ![1/6, 1/3, 1/3, 1/3]
  have hlo : ∀ i, 0 < x i := by intro i; fin_cases i <;> norm_num [x]
  have hhi : ∀ i, x i < 1 := by intro i; fin_cases i <;> norm_num [x]
  obtain ⟨step, hstep, hstepWidth, z, hz, hbetter⟩ :=
    positive_endpoint_improves (fun _ => 0) x (fun _ => 1) hlo hhi v hv (width k) (hw k)
  let q (i : Fin m) : ℝ := if i = k then step else 0
  have hq (i : Fin m) : 0 ≤ q i ∧ q i ≤ width i := by
    by_cases he : i = k
    · subst i
      simpa [q] using And.intro hstep.le hstepWidth
    · simpa [q, he] using (hw i).le
  obtain ⟨j, hj⟩ := hOpt z q hz hq
  have hscore : realMotion x j + (bias j : ℝ) = 1 / 6 := by
    fin_cases j <;> norm_num [realMotion, x, bias]
  have hsum : (∑ i, q i * (column (columns i) j : ℝ)) = step * v j := by
    rw [Finset.sum_eq_single k]
    · simp [q, v]
    · intro i _ hi
      simp [q, hi]
    · simp
  unfold realScore at hj
  rw [hsum] at hj
  linarith only [hscore, hbetter j, hj]

/-- A maximizing face of the exceptional form has original-grid score loss seven thirds. -/
theorem recognized_face_has_sharp_gap {ι : Type*} [Fintype ι] {m : ℕ}
    (axes : Fin 4 ⊕ Fin m ≃ ι) (l u : ι → ℤ) (vertex : ι → ℝ) (t : ℝ)
    (a : Fin 5 → ι → ℤ) (c : Fin 5 → ℤ) (columns : Fin m → Pattern)
    (grid originalOffset : ℤ)
    (hv : ∀ i, (l i : ℝ) ≤ vertex i ∧ vertex i ≤ (u i : ℝ))
    (hFrac : ∀ i, (⌊vertex (axes (Sum.inl i))⌋ : ℝ) < vertex (axes (Sum.inl i)))
    (hInt : ∀ i, ¬ (⌊vertex (axes (Sum.inr i))⌋ : ℝ) < vertex (axes (Sum.inr i)))
    (hEndpoint : ∀ i, vertex (axes (Sum.inr i)) = (l (axes (Sum.inr i)) : ℝ) ∨
      vertex (axes (Sum.inr i)) = (u (axes (Sum.inr i)) : ℝ))
    (hPos : ∀ i, l (axes (Sum.inr i)) < u (axes (Sum.inr i)))
    (hPart : ∀ i, nearestDistance (vertex (axes (Sum.inl i))) = fractionalPoint i)
    (hRows : ∀ j i, a j (axes (Sum.inl i)) *
      boxDirection (l (axes (Sum.inl i))) (vertex (axes (Sum.inl i))) = basisCoeff j i)
    (hCols : ∀ j i, a j (axes (Sum.inr i)) *
      boxDirection (l (axes (Sum.inr i))) (vertex (axes (Sum.inr i))) = column (columns i) j)
    (hTight : ∀ j, (c j : ℝ) + ∑ i, (a j i : ℝ) * vertex i = t)
    (hOpt : ∀ w : ι → ℝ, (∀ i, (l i : ℝ) ≤ w i ∧ w i ≤ (u i : ℝ)) →
      ∃ j, (c j : ℝ) + ∑ i, (a j i : ℝ) * w i ≤ t)
    (hGrid : ∀ p : ℤ, p ≤ grid ↔ ∃ w : ι → ℤ, (∀ i, l i ≤ w i ∧ w i ≤ u i) ∧
      ∀ j, p ≤ originalOffset + 2 * (c j + ∑ i, a j i * w i)) :
    (originalOffset : ℝ) + 2 * t - (grid : ℝ) = 7 / 3 := by
  let anchor (i : ι) := boxAnchor (vertex i)
  let dir (i : ι) := boxDirection (l i) (vertex i)
  let width (k : Fin m) := (u (axes (Sum.inr k)) : ℝ) - l (axes (Sum.inr k))
  let offset (j : Fin 5) := c j + ∑ i, a j i * anchor i
  let calibrated (j : Fin 5) := bias j - ∑ i, a j i * anchor i
  have hc (j : Fin 5) : calibrated j + ∑ i, a j i * anchor i = 0 + bias j := by
    unfold calibrated
    omega
  have hChart : coordinateChart axes l vertex fractionalPoint (fun _ => 0) = vertex := by
    have hP : (fun i => nearestDistance (vertex (axes (Sum.inl i)))) = fractionalPoint :=
      funext hPart
    rw [← hP]
    exact vertex_chart axes l vertex hFrac hInt
  have hFormula (v : Fin 4 → ℝ) (q : Fin m → ℝ) (j : Fin 5) :
      (c j : ℝ) + ∑ i, (a j i : ℝ) * coordinateChart axes l vertex v q i =
        (offset j : ℝ) + realScore columns v q j - (bias j : ℝ) := by
    have h := exceptional_real_affine_score axes a calibrated anchor dir columns 0
      hRows hCols hc v q j
    change (calibrated j : ℝ) + ∑ i, (a j i : ℝ) * coordinateChart axes l vertex v q i =
      (0 : ℤ) + realScore columns v q j at h
    have ho : (c j : ℝ) - (calibrated j : ℝ) = (offset j : ℝ) - (bias j : ℝ) := by
      exact_mod_cast (show c j - calibrated j = offset j - bias j by dsimp [calibrated, offset]; ring)
    rw [Int.cast_zero, zero_add] at h
    linarith only [h, ho]
  have ht (j : Fin 5) : realMotion fractionalPoint j + (offset j : ℝ) = t := by
    have h := hFormula fractionalPoint (fun _ => 0) j
    rw [hChart, hTight] at h
    simp [realScore] at h
    linarith only [h]
  obtain ⟨floor, hFloor, hc'⟩ := offsets_of_tight_face offset t ht
  have hBias (j : Fin 5) : c j + ∑ i, a j i * anchor i = floor + bias j := hc' j
  have hNonpos : ∀ i, weighted (column (columns i)) ≤ 0 := by
    apply optimal_face_inward_columns_nonpositive columns width
    · intro i
      exact sub_pos.mpr (by exact_mod_cast hPos i)
    · intro v q hV hQ
      have hlegal := chart_legal axes l u vertex hv hFrac hInt hEndpoint v q hV hQ
      obtain ⟨j, hj⟩ := hOpt _ hlegal
      rw [hFormula] at hj
      have ho : (offset j : ℝ) = (floor : ℝ) + (bias j : ℝ) := by exact_mod_cast hc' j
      exact ⟨j, by linarith only [hj, ho, hFloor]⟩
  let liftInt (v : Fin 4 → ℤ) (q : Fin m → ℕ) (i : ι) : ℤ :=
    anchor i + dir i * Sum.elim v (fun k => (q k : ℤ)) (axes.symm i)
  let legal (v : Fin 4 → ℤ) (q : Fin m → ℕ) : Prop :=
    ∀ i, l i ≤ liftInt v q i ∧ liftInt v q i ≤ u i
  have hZero : legal (fun _ => 0) (fun _ => 0) := by
    have hlegal := chart_legal axes l u vertex hv hFrac hInt hEndpoint (fun _ => 0) (fun _ => 0)
      (fun _ => by norm_num) (fun i => ⟨le_rfl, sub_nonneg.mpr (by exact_mod_cast (hPos i).le)⟩)
    intro i
    have hcheck := hlegal i
    obtain ⟨j, rfl⟩ := axes.surjective i
    cases j <;> simp only [liftInt, coordinateChart, Equiv.symm_apply_apply,
      Sum.elim_inl, Sum.elim_inr, Nat.cast_zero, mul_zero, add_zero] at hcheck ⊢ <;>
      exact_mod_cast hcheck
  have hGrid' (p : ℤ) : p ≤ grid ↔ ∃ v q, legal v q ∧ ∀ j,
      p ≤ originalOffset + 2 * (c j + ∑ i, a j i * liftInt v q i) := by
    rw [hGrid]
    constructor
    · rintro ⟨w, hw, hscore⟩
      have hIn (k : Fin m) : 0 ≤ dir (axes (Sum.inr k)) * (w (axes (Sum.inr k)) - anchor (axes (Sum.inr k))) := by
        let i := axes (Sum.inr k)
        have hiInt : ¬ (⌊vertex i⌋ : ℝ) < vertex i := hInt k
        have hAnchor : anchor i = ⌊vertex i⌋ := by
          unfold anchor boxAnchor
          exact ite_eq_right hiInt
        have hFloor : (⌊vertex i⌋ : ℝ) = vertex i :=
          le_antisymm (Int.floor_le _) (le_of_not_gt (hInt k))
        by_cases he : ⌊vertex i⌋ = l i
        · have hd : dir i = 1 := by
            unfold dir boxDirection
            rw [ite_eq_right hiInt, ite_eq_left he]
          change 0 ≤ dir i * (w i - anchor i)
          rw [hd, hAnchor, he, one_mul]
          exact sub_nonneg.mpr (hw i).1
        · have hh : vertex i = (u i : ℝ) :=
            (hEndpoint k).resolve_left fun he' => he (by exact_mod_cast hFloor.trans he')
          have hfu : ⌊vertex i⌋ = u i := by exact_mod_cast hFloor.trans hh
          have hd : dir i = -1 := by
            unfold dir boxDirection
            rw [ite_eq_right hiInt, ite_eq_right he]
          change 0 ≤ dir i * (w i - anchor i)
          rw [hd, hAnchor, hfu]
          linarith only [(hw i).2]
      obtain ⟨v, q, hLift⟩ := reconstruct_lattice_point axes anchor dir w
        (fun i => boxDirection_sign (l i) (vertex i)) hIn
      have hwEq : liftInt v q = w := funext hLift
      refine ⟨v, q, ?_, fun j => by simpa only [hwEq] using hscore j⟩
      change ∀ i, l i ≤ liftInt v q i ∧ liftInt v q i ≤ u i
      simpa only [hwEq] using hw
    · rintro ⟨v, q, hvq, hs⟩
      exact ⟨liftInt v q, hvq, hs⟩
  have hp := sharp_grid_from_affine_normal_form a c anchor dir axes columns originalOffset floor grid
    hRows hCols hBias hNonpos legal hZero hGrid'
  rw [hp]
  push_cast
  linarith only [hFloor]

end D5.S3.Combinatorics.Polycubes.FiveRowEqualityEndpoint
