/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/L1JungGap/SylvesterWitness
   generality: G
   mirror-B: none(waiver:covered-by-l1-jung-exact-and-cube-gap-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The order-eight Sylvester cloud has diameter one and circumradius seven eighths. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.SignProjection

/-! # The order-eight Sylvester Jung witness -/

namespace SimpleGraph.L1JungGap

open LpHullGap (CoordinateSpace)
open scoped BigOperators

private def walsh (i : Fin 8) (k : Fin 7) : ℤ :=
  let j := k.val + 1
  if ((i.val &&& j).testBit 0 ^^ (i.val &&& j).testBit 1 ^^ (i.val &&& j).testBit 2)
  then -1 else 1

private theorem walsh_sign (i : Fin 8) (k : Fin 7) :
    walsh i k = 1 ∨ walsh i k = -1 := by
  simp only [walsh]
  split <;> simp

set_option maxRecDepth 4096 in
private theorem walsh_column_sum : ∀ k : Fin 7, ∑ i : Fin 8, walsh i k = 0 := by
  decide

set_option maxRecDepth 4096 in
private theorem walsh_pair_sum : ∀ i j : Fin 8, i ≠ j →
    ∑ k : Fin 7, |walsh i k - walsh j k| = 8 := by
  decide

private theorem l1_norm {d : ℕ} (x : CoordinateSpace 1 d) : ‖x‖ = ∑ k, |x k| := by
  simpa only [Real.rpow_one] using LpHullGap.coordinate_norm_rpow (p := 1) (by norm_num) x

private noncomputable def sylvester (d : ℕ) (i : Fin 8) :
    CoordinateSpace 1 d :=
  WithLp.toLp (ENNReal.ofReal (1 : ℝ)) fun k =>
    if h : k.val < 7 then (walsh i ⟨k.val, h⟩ : ℝ) / 8 else 0

/-- The eight scaled Sylvester rows, padded with zeros, have pairwise unit
distance and attain ambient circumradius seven eighths. -/
theorem exists_sylvester_cloud {d : ℕ} (hd : 7 ≤ d) :
    ∃ y : Fin 8 → CoordinateSpace 1 d,
      (∀ i j, i ≠ j → ‖y i - y j‖ = 1) ∧
      (∀ i, ‖y i‖ = 7 / 8) ∧
      ∀ c : CoordinateSpace 1 d, ∃ i, 7 / 8 ≤ ‖y i - c‖ := by
  classical
  let y := sylvester d
  let j : Fin 7 ↪ Fin d := Fin.castLEEmb hd
  have hj (k : Fin d) : k ∈ Finset.univ.map j ↔ k.val < 7 := by
    constructor
    · rintro hk
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hk
      exact a.isLt
    · intro hk
      exact Finset.mem_map.mpr ⟨⟨k.val, hk⟩, Finset.mem_univ _, Fin.ext rfl⟩
  have hy (i : Fin 8) (k : Fin 7) : y i (j k) = (walsh i k : ℝ) / 8 := by
    simp [y, sylvester, j, k.isLt]
  have hzero (i : Fin 8) (k : Fin d) (hk : k ∉ Finset.univ.map j) : y i k = 0 :=
    dite_eq_right (fun h => hk ((hj k).mpr h))
  have hsum (f : Fin d → ℝ) (hf : ∀ k, k ∉ Finset.univ.map j → f k = 0) :
      ∑ k : Fin d, f k = ∑ k : Fin 7, f (j k) := by
    rw [← Finset.sum_map]
    exact (Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => hf k hk)).symm
  have hnorm (i : Fin 8) : ‖y i‖ = 7 / 8 := by
    rw [l1_norm, hsum _ (fun k hk => by rw [hzero _ _ hk, abs_zero])]
    have hk (k : Fin 7) : |y i (j k)| = (1 : ℝ) / 8 := by
      rcases walsh_sign i k with h | h <;> norm_num [hy, h]
    simp [hk]
    norm_num
  refine ⟨y, ?_, hnorm, ?_⟩
  · intro a b hab
    rw [l1_norm, hsum _ (fun k hk => by simp [PiLp.sub_apply, hzero _ _ hk])]
    simp_rw [PiLp.sub_apply, hy, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8),
      div_eq_mul_inv, ← Finset.sum_mul]
    have he : (∑ k : Fin 7, |(walsh a k : ℝ) - (walsh b k : ℝ)|) = 8 := by
      exact_mod_cast walsh_pair_sum a b hab
    rw [he]
    norm_num
  · intro c
    let f (i : Fin 8) := ∑ k : Fin 7, (walsh i k : ℝ) * (y i (j k) - c (j k))
    have hf (i : Fin 8) : f i ≤ ‖y i - c‖ := by
      rw [l1_norm]
      calc
        f i ≤ ∑ k : Fin 7, |y i (j k) - c (j k)| := by
          apply Finset.sum_le_sum
          intro k _
          rcases walsh_sign i k with h | h
          · simpa [h] using le_abs_self (y i (j k) - c (j k))
          · simpa [h] using neg_le_abs (y i (j k) - c (j k))
        _ ≤ ∑ k : Fin d, |(y i - c) k| := by
          simp only [PiLp.sub_apply]
          let a (k : Fin d) := |y i k - c k|
          change (∑ k : Fin 7, a (j k)) ≤ ∑ k : Fin d, a k
          rw [← Finset.sum_map (f := a)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
    have hcol (k : Fin 7) : ∑ i : Fin 8, (walsh i k : ℝ) = 0 := by
      exact_mod_cast walsh_column_sum k
    have hprod (i : Fin 8) (k : Fin 7) : (walsh i k : ℝ) * y i (j k) = 1 / 8 := by
      rcases walsh_sign i k with h | h <;> norm_num [hy, h]
    have htotal : ∑ i, f i = 7 := by
      simp only [f]
      rw [Finset.sum_comm]
      simp only [mul_sub, hprod, Finset.sum_sub_distrib, ← Finset.sum_mul, hcol,
        zero_mul, sub_zero]
      norm_num
    by_contra! h
    have hl := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty : (Finset.univ : Finset (Fin 8)).Nonempty)
      (fun i _ => (hf i).trans_lt (h i))
    norm_num [htotal] at hl

end SimpleGraph.L1JungGap
