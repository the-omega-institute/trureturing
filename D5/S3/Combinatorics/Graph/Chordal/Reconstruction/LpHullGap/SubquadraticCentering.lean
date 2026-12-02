/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/SubquadraticCentering
   generality: G
   mirror-B: none(waiver:covered-by-universal-lp-hull-and-projection-gap-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Double centering contracts the distance error and gives the centered Gram error. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.SubquadraticRadius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Double centering and the augmented sign Gram matrix -/

namespace SimpleGraph.LpHullGap

open scoped BigOperators

private noncomputable def average {ι : Type*} [Fintype ι] (f : ι → ℝ) :=
  (∑ i, f i) / Fintype.card ι

private noncomputable def centerRows {ι : Type*} [Fintype ι] (M : ι → ι → ℝ) (i j : ι) :=
  M i j - average (M i)

private noncomputable def centerColumns {ι : Type*} [Fintype ι] (M : ι → ι → ℝ) (i j : ι) :=
  M i j - average (fun k => M k j)

private noncomputable def centerBoth {ι : Type*} [Fintype ι] (M : ι → ι → ℝ) :=
  centerColumns (centerRows M)

private theorem centered_square_sum_le {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    (∑ i, (f i - average f) ^ 2) ≤ ∑ i, f i ^ 2 := by
  let b := average f
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hb : ∑ i, f i = n * b := by
    dsimp [b, average, n]
    field_simp
  change (∑ i, (f i - b) ^ 2) ≤ ∑ i, f i ^ 2
  have he (i : ι) : (f i - b) ^ 2 = f i ^ 2 - (2 * b) * f i + b ^ 2 := by ring
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change (∑ i, f i ^ 2) - 2 * b * (∑ i, f i) + n * b ^ 2 ≤ _
  rw [hb]
  nlinarith only [mul_nonneg hn.le (sq_nonneg b)]

private theorem centerBoth_contraction {ι : Type*} [Fintype ι] [Nonempty ι]
    (M : ι → ι → ℝ) : (∑ i, ∑ j, centerBoth M i j ^ 2) ≤ ∑ i, ∑ j, M i j ^ 2 := by
  calc
    _ = ∑ j, ∑ i, centerBoth M i j ^ 2 := Finset.sum_comm
    _ ≤ ∑ j, ∑ i, centerRows M i j ^ 2 := Finset.sum_le_sum fun j _ =>
      centered_square_sum_le (fun i => centerRows M i j)
    _ = ∑ i, ∑ j, centerRows M i j ^ 2 := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun i _ => centered_square_sum_le (M i)

private theorem avg_sub {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    average (fun i => f i - g i) = average f - average g := by
  simp only [average, Finset.sum_sub_distrib, sub_div]

private theorem avg_add {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    average (fun i => f i + g i) = average f + average g := by
  simp only [average, Finset.sum_add_distrib, add_div]

private theorem avg_const {ι : Type*} [Fintype ι] [Nonempty ι] (c : ℝ) :
    average (fun _ : ι => c) = c := by
  simp only [average, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ c (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private theorem avg_mul {ι : Type*} [Fintype ι] (c : ℝ) (f : ι → ℝ) :
    average (fun i => c * f i) = c * average f := by
  simp only [average, ← Finset.mul_sum, mul_div_assoc]

private theorem avg_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → κ → ℝ) :
    average (fun i => ∑ k, f i k) = ∑ k, average (fun i => f i k) := by
  simp only [average, ← Finset.sum_div]
  rw [Finset.sum_comm]

private theorem center_distances {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (T : ι → κ → ℝ) (i j : ι) :
    centerBoth (fun i j => ∑ k, (T i k - T j k) ^ 2) i j =
      (-2) * ∑ k, (T i k - average (fun l => T l k)) * (T j k - average (fun l => T l k)) := by
  have he (i j : ι) (k : κ) : (T i k - T j k) ^ 2 =
      T i k ^ 2 + T j k ^ 2 - (2 * T i k) * T j k := by ring
  have hrow (a b : ι) :
      centerRows (fun i j => ∑ k, (T i k - T j k) ^ 2) a b =
        ∑ k, (T b k ^ 2 - average (fun l => T l k ^ 2) -
          (2 * T a k) * (T b k - average (fun l => T l k))) := by
    unfold centerRows
    simp_rw [he]
    rw [avg_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [avg_sub, avg_add, avg_const, avg_mul]
    ring
  unfold centerBoth centerColumns
  simp_rw [hrow]
  rw [avg_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [avg_sub, avg_const]
  have hm : average (fun l => 2 * T l k * (T j k - average (fun l => T l k))) =
      (2 * (T j k - average (fun l => T l k))) * average (fun l => T l k) := by
    rw [show (fun l => 2 * T l k * (T j k - average (fun l => T l k))) =
        (fun l => (2 * (T j k - average (fun l => T l k))) * T l k) by funext l; ring, avg_mul]
  rw [hm]
  ring

private theorem center_sub {ι : Type*} [Fintype ι] (M N : ι → ι → ℝ) (i j : ι) :
    centerBoth (fun a b => M a b - N a b) i j = centerBoth M i j - centerBoth N i j := by
  have he (a b : ι) : centerRows (fun a b => M a b - N a b) a b =
      centerRows M a b - centerRows N a b := by
    unfold centerRows
    rw [avg_sub]
    ring
  unfold centerBoth centerColumns
  simp_rw [he, avg_sub]
  ring

private theorem center_unit_distance {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (i j : ι) :
    centerBoth (fun a b : ι => if a = b then (0 : ℝ) else 1) i j =
      (Fintype.card ι : ℝ)⁻¹ - (if i = j then 1 else 0) := by
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hav (i : ι) : average (fun j : ι => if i = j then (0 : ℝ) else 1) = 1 - n⁻¹ := by
    have h (j : ι) : (if i = j then (0 : ℝ) else 1) = 1 - (if i = j then 1 else 0) := by
      split <;> norm_num
    simp_rw [h, avg_sub, avg_const]
    unfold average
    simp [n, one_div]
  have hav' (j : ι) : average (fun i : ι => if i = j then (0 : ℝ) else 1) = 1 - n⁻¹ := by
    simpa only [eq_comm] using hav j
  unfold centerBoth centerColumns centerRows
  simp_rw [hav, avg_sub, hav', avg_const, sub_self, sub_zero]
  split <;> ring


noncomputable def gramAugment {m d : ℕ} (T : Fin m → Fin d → ℝ) (c : ℝ)
    (i : Fin m) : Fin (d + 1) → ℝ := Fin.cases c (T i)

private theorem augmented_column_defect {d : ℕ} (T : Fin (d + 1) → Fin d → ℝ) (c : ℝ)
    (hc : ((d : ℝ) + 1) * c ^ 2 = 1 / 2) :
    (∑ k, ∑ l, ((∑ i, gramAugment T c i k * gramAugment T c i l) -
      if k = l then 1 / 2 else 0) ^ 2) =
      (∑ k, ∑ l, ((∑ i, T i k * T i l) - if k = l then 1 / 2 else 0) ^ 2) +
        2 * ∑ k, (c * ∑ i, T i k) ^ 2 := by
  classical
  have hzero : (∑ _i : Fin (d + 1), c * c) = 1 / 2 := by
    simpa [Finset.sum_const, nsmul_eq_mul, pow_two] using hc
  let F (k l : Fin (d + 1)) : ℝ :=
    ((∑ i, gramAugment T c i k * gramAugment T c i l) - if k = l then 1 / 2 else 0) ^ 2
  change (∑ k, ∑ l, F k l) = _
  have hSplit (k : Fin (d + 1)) :
      (∑ l, F k l) = F k 0 + ∑ l : Fin d, F k l.succ := Fin.sum_univ_succ _
  rw [Fin.sum_univ_succ]
  simp_rw [hSplit]
  have he (k : Fin d) : (∑ i, T i k * c) = c * ∑ i, T i k := by
    simp_rw [mul_comm (T _ _)]
    rw [Finset.mul_sum]
  simp only [F, gramAugment, Fin.cases_zero, Fin.cases_succ, hzero, ite_true,
    sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, Ne.symm (Fin.succ_ne_zero _),
    Fin.succ_ne_zero, Fin.succ_inj, ite_false, sub_zero, he, ← Finset.mul_sum, Finset.sum_add_distrib]
  ring

/-- Double centering maps a powered distance error to a Gram error. Appending a
constant column transfers the estimate to the square uncentered sign matrix. -/
theorem augmented_gram_error_of_distances {d : ℕ} (T : Fin (d + 1) → Fin d → ℝ) {E : ℝ}
    (hE : 0 ≤ E)
    (hD : (∑ i, ∑ j, ((∑ k, (T i k - T j k) ^ 2) - if i = j then 0 else 1) ^ 2)
      ≤ (2 * E) ^ 2) :
    let n : ℝ := (d : ℝ) + 1
    let c := Real.sqrt (1 / (2 * n))
    let z (k : Fin d) := Real.sqrt n * ((∑ i, T i k) / n)
    let Z := ∑ k, z k ^ 2
    (∑ i, ∑ j, ((∑ k, gramAugment T c i k * gramAugment T c j k) -
      if i = j then 1 / 2 else 0) ^ 2) ≤ (E + Z) ^ 2 + Z := by
  classical
  dsimp only
  let n : ℝ := (d : ℝ) + 1
  let c := Real.sqrt (1 / (2 * n))
  let b (k : Fin d) := (∑ i, T i k) / n
  let S (i : Fin (d + 1)) (k : Fin d) := T i k - b k
  let z (k : Fin d) := Real.sqrt n * b k
  let Z := ∑ k, z k ^ 2
  have hn : 0 < n := by dsimp [n]; positivity
  have hc' : c ^ 2 = 1 / (2 * n) := Real.sq_sqrt (by positivity)
  have hc : n * c ^ 2 = 1 / 2 := by rw [hc']; field_simp
  have hz (k : Fin d) : ∑ i, T i k = n * b k := by
    dsimp [b]; field_simp
  have hS (k : Fin d) : ∑ i, S i k = 0 := by
    simp only [S, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, hz, sub_self, n]
  have hSoff : 2 * ∑ k, (c * ∑ i, S i k) ^ 2 = 0 := by simp [hS]
  let D (i j : Fin (d + 1)) := (∑ k, (T i k - T j k) ^ 2) - if i = j then 0 else 1
  have hrow (i j : Fin (d + 1)) :
      ((∑ k, gramAugment S c i k * gramAugment S c j k) - if i = j then 1 / 2 else 0) =
        -centerBoth D i j / 2 := by
    have h : centerBoth (fun i j => ∑ k, (T i k - T j k) ^ 2) i j = (-2) *
        ∑ k, S i k * S j k := by
      simpa only [S, b, average, Fintype.card_fin, Nat.cast_add, Nat.cast_one, n]
        using center_distances T i j
    simp only [Fin.sum_univ_succ, gramAugment, Fin.cases_zero, Fin.cases_succ, ← pow_two, hc']
    simp only [D, center_sub, h, center_unit_distance, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    change _ = -((-2) * (∑ k, S i k * S j k) - (n⁻¹ - _)) / 2
    split <;> field_simp <;> ring
  have hW : (∑ i, ∑ j, ((∑ k, gramAugment S c i k * gramAugment S c j k) -
      if i = j then 1 / 2 else 0) ^ 2) ≤ E ^ 2 := by
    simp_rw [hrow, div_pow, neg_sq, ← Finset.sum_div]
    apply (div_le_iff₀ (by norm_num : 0 < (2 : ℝ) ^ 2)).mpr
    exact ((centerBoth_contraction D).trans hD).trans_eq (by ring)
  rw [square_gram_defect_eq, augmented_column_defect _ _ hc, hSoff, add_zero] at hW
  have hcross (k l : Fin d) :
      (∑ i, T i k * T i l) = (∑ i, S i k * S i l) + z k * z l := by
    have he (i : Fin (d + 1)) : T i k * T i l =
        S i k * S i l + b k * S i l + b l * S i k + b k * b l := by dsimp [S]; ring
    simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, hS, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn' : (Real.sqrt n) ^ 2 = n := Real.sq_sqrt hn.le
    dsimp [z, n] at hn' ⊢
    rw [show Real.sqrt ((d : ℝ) + 1) * b k * (Real.sqrt ((d : ℝ) + 1) * b l) =
      (Real.sqrt ((d : ℝ) + 1)) ^ 2 * (b k * b l) by ring, hn']
    push_cast
    ring
  have hoff : 2 * ∑ k, (c * ∑ i, T i k) ^ 2 = Z := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hsq : z k ^ 2 = n * b k ^ 2 := by rw [show z k = _ from rfl, mul_pow, Real.sq_sqrt hn.le]
    rw [hz, hsq, mul_pow, hc', mul_pow]
    field_simp
  rw [square_gram_defect_eq, augmented_column_defect _ _ hc, hoff]
  simp_rw [hcross]
  exact gram_augmentation_error (fun k l => ∑ i, S i k * S i l) z hE hW

end SimpleGraph.LpHullGap
