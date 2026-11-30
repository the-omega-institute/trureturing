/- GID: D5/S3/Combinatorics/SpectralGraph/PerronDiameter/CoordinateBounds
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/PerronDiameter/CoordinateBounds
   mirror-E: none(waiver:noncomputational-theorem)
   anchors: [mathlib/module/Mathlib.Algebra.Order.BigOperators.Ring.Finset]
   utility: none
   digest: The square of the coordinate sum of a normalized nonnegative metric eigenvector has a lower bound in terms of the order and diameter. -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.SpectralGraph.PerronDiameter.CoordinateBounds

/-- For a finite metric kernel with off-diagonal entries in `[1, d]`, the square
of the coordinate sum of a nonnegative unit eigenvector is bounded below by
`((d + 1) * n + d - 1) / (2 * d)`, where `n` is the number of coordinates. -/
theorem sq_sum_lower_bound {ι : Type*} [Fintype ι]
    (D : ι → ι → ℝ) (d : ℝ) (v : ι → ℝ) (lam : ℝ)
    (hcard : 2 ≤ Fintype.card ι)
    (hdiag : ∀ i, D i i = 0) (hsymm : ∀ i j, D i j = D j i)
    (htriangle : ∀ i j k, D i k ≤ D i j + D j k)
    (hentry : ∀ i j, i ≠ j → 1 ≤ D i j ∧ D i j ≤ d)
    (hv : ∀ i, 0 ≤ v i) (hnorm : (∑ i, v i ^ 2) = 1)
    (heigen : ∀ i, (∑ j, D i j * v j) = lam * v i) :
    (d + 1) * (Fintype.card ι : ℝ) + d - 1 ≤ 2 * d * (∑ i, v i) ^ 2 := by
  classical
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp hcard
  have hd : 1 ≤ d := (hentry i j hij).1.trans (hentry i j hij).2
  let n : ℝ := Fintype.card ι
  let S : ℝ := ∑ i, v i
  change (d + 1) * n + d - 1 ≤ 2 * d * S ^ 2
  have hn : 2 ≤ n := by
    dsimp only [n]
    exact_mod_cast hcard
  have hS : 0 < S := by
    by_contra! h
    have hzero : S = 0 := le_antisymm h (Finset.sum_nonneg fun i _ => hv i)
    have hvzero (i : ι) : v i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hv j)).mp hzero i (Finset.mem_univ i)
    simp [hvzero] at hnorm

  -- Sum the eigenvector equations using the lower bound on each column sum.
  have hcolumn (j : ι) : n - 1 ≤ ∑ i, D i j := by
    have hcount : ((Finset.univ.erase j).card : ℝ) + 1 = n := by
      dsimp only [n]
      exact_mod_cast Finset.card_erase_add_one (Finset.mem_univ j)
    calc
      n - 1 = ∑ i ∈ Finset.univ.erase j, (1 : ℝ) := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact sub_eq_of_eq_add hcount.symm
      _ ≤ ∑ i ∈ Finset.univ.erase j, D i j :=
        Finset.sum_le_sum fun i hi => (hentry i j (Finset.mem_erase.mp hi).1).1
      _ = ∑ i, D i j := by
        simpa only [hdiag j, add_zero] using
          (Finset.sum_erase_add Finset.univ (fun i => D i j) (Finset.mem_univ j))
  have hlam : n - 1 ≤ lam := by
    apply le_of_mul_le_mul_right _ hS
    calc
      (n - 1) * S = ∑ j, (n - 1) * v j := Finset.mul_sum _ _ _
      _ ≤ ∑ j, (∑ i, D i j) * v j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcolumn j) (hv j)
      _ = ∑ i, ∑ j, D i j * v j := by
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
      _ = lam * S := by
        simp_rw [heigen]
        exact (Finset.mul_sum _ _ _).symm
  have hlam_pos : 0 < lam := (by linarith only [hn] : 0 < n - 1).trans_le hlam

  -- Bound the quadratic form using the triangle inequality through coordinate i.
  have hquadratic : (∑ j, v j * (∑ k, D j k * v k)) = lam := by
    simp_rw [heigen, show ∀ x : ℝ, x * (lam * x) = lam * x ^ 2 by intro x; ring]
    rw [← Finset.mul_sum, hnorm, mul_one]
  have hlower (i : ι) : 1 ≤ 2 * S * v i := by
    have hrow (j : ι) : (∑ k, D j k * v k) ≤ D i j * S + lam * v i := by
      calc
        (∑ k, D j k * v k) ≤ ∑ k, (D j i + D i k) * v k :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_right (htriangle j i k) (hv k)
        _ = D i j * S + lam * v i := by
          simp_rw [add_mul]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, heigen i, hsymm j i]
    apply le_of_mul_le_mul_right _ hlam_pos
    calc
      1 * lam = ∑ j, v j * (∑ k, D j k * v k) := by rw [hquadratic, one_mul]
      _ ≤ ∑ j, (v j * D i j * S + v j * (lam * v i)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        calc
          _ ≤ v j * (D i j * S + lam * v i) :=
            mul_le_mul_of_nonneg_left (hrow j) (hv j)
          _ = _ := by ring
      _ = (2 * S * v i) * lam := by
        have hweighted : (∑ j, v j * D i j) = lam * v i := by
          simpa only [mul_comm (v _) (D i _)] using (heigen i)
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hweighted]
        change (lam * v i) * S + S * (lam * v i) = _
        ring

  -- Remove the diagonal term before applying the upper entry bound.
  let B : ℝ := n - 1 + d
  have hupper (i : ι) : B * v i ≤ d * S := by
    have hsplit : (∑ j ∈ Finset.univ.erase i, v j) = S - v i :=
      eq_sub_of_add_eq (Finset.sum_erase_add Finset.univ v (Finset.mem_univ i))
    have hrow : lam * v i ≤ d * (S - v i) := by
      calc
        lam * v i = ∑ j ∈ Finset.univ.erase i, D i j * v j := by
          rw [← heigen i]
          symm
          simpa only [hdiag i, zero_mul, add_zero] using
            (Finset.sum_erase_add Finset.univ (fun j => D i j * v j) (Finset.mem_univ i))
        _ ≤ ∑ j ∈ Finset.univ.erase i, d * v j :=
          Finset.sum_le_sum fun j hj =>
            mul_le_mul (hentry i j (Finset.mem_erase.mp hj).1.symm).2 le_rfl
              (hv j) (zero_le_one.trans hd)
        _ = d * (S - v i) := by rw [← Finset.mul_sum, hsplit]
    calc
      B * v i = (n - 1) * v i + d * v i := add_mul _ _ _
      _ ≤ lam * v i + d * v i :=
        add_le_add (mul_le_mul_of_nonneg_right hlam (hv i)) le_rfl
      _ ≤ d * S := by linarith only [hrow]

  -- Multiply the two coordinate gaps and sum, using the unit square norm.
  have hgap : 0 ≤ ∑ i, (2 * S * v i - 1) * (d * S - B * v i) :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (sub_nonneg.mpr (hlower i)) (sub_nonneg.mpr (hupper i))
  have hsum :
      (∑ i, (2 * S * v i - 1) * (d * S - B * v i)) =
        (2 * d * S ^ 2 - ((d + 1) * n + d - 1)) * S := by
    calc
      _ = ∑ i, ((2 * d * S ^ 2 + B) * v i - (2 * S * B) * v i ^ 2 - d * S) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, hnorm]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change (2 * d * S ^ 2 + B) * S - 2 * S * B * 1 - n * (d * S) = _
        dsimp only [B]
        ring
  rw [hsum] at hgap
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hgap hS)

#print axioms sq_sum_lower_bound

end D5.S3.Combinatorics.SpectralGraph.PerronDiameter.CoordinateBounds
