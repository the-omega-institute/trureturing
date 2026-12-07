/- GID: D5/S3/LinearAlgebra/Matrix/PolynomialSmithObstruction
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/PolynomialSmithObstruction
   mirror-E: none(waiver:noncomputational)
   anchors: [mathlib/module/Mathlib.Algebra.Polynomial.BigOperators, mathlib/module/Mathlib.Algebra.Polynomial.Degree.Units]
   utility: none
   digest: A specialization rank increase below the determinant degree threshold excludes polynomial Smith form. -/

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Interval.Finset.Fin

/-!
# A specialization-rank obstruction to polynomial Smith forms

For a square polynomial matrix with nonzero determinant and a Smith normal form, two
evaluations over the same coefficient map cannot have different ranks if the lower rank
is less than the matrix size minus the determinant degree. This applies to the two
evaluations over `ZMod 2` used for Conjecture 3 of arXiv:2202.02821v1, p. 33.
-/

open Polynomial
open scoped BigOperators

namespace Matrix

/-- A square matrix has a Smith normal form if invertible left and right multipliers carry it
to a diagonal whose entries are ordered by divisibility. Unit determinants express
invertibility over the coefficient ring via `Matrix.isUnit_iff_isUnit_det`. -/
def HasSmithNormalForm {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ (U V : Matrix (Fin n) (Fin n) R) (d : Fin n → R),
    IsUnit U.det ∧ IsUnit V.det ∧ U * M * V = diagonal d ∧
      ∀ ⦃i j⦄, i ≤ j → d i ∣ d j

/-- If two specializations through the same coefficient map have different ranks, with the
lower one below the matrix size minus the determinant degree, the matrix has no Smith
normal form over the polynomial ring. -/
theorem not_hasSmithNormalForm_of_evalTwo_rank_drop
    {R K : Type*} [CommRing R] [IsDomain R] [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R[X]) (ρ : R →+* K) (a b : K)
    (hdet : M.det ≠ 0)
    (hlow : (M.map (eval₂RingHom ρ a)).rank < n - M.det.natDegree)
    (hdrop : (M.map (eval₂RingHom ρ a)).rank < (M.map (eval₂RingHom ρ b)).rank) :
    ¬ M.HasSmithNormalForm := by
  classical
  rintro ⟨U, V, d, hU, hV, hSmith, hdvd⟩
  have hprod : (∏ j, d j) = U.det * M.det * V.det := by
    simpa only [det_mul, det_diagonal] using (congrArg det hSmith).symm
  have hnonzero : ∀ j, d j ≠ 0 := by
    have hprod_ne : (∏ j, d j) ≠ 0 := by
      rw [hprod]
      exact mul_ne_zero (mul_ne_zero hU.ne_zero hdet) hV.ne_zero
    exact fun j => Finset.prod_ne_zero_iff.mp hprod_ne j (Finset.mem_univ j)
  have hdegree : (∑ j, (d j).natDegree) = M.det.natDegree := by
    rw [← natDegree_prod _ _ (fun j _ => hnonzero j), hprod,
      natDegree_mul (mul_ne_zero hU.ne_zero hdet) hV.ne_zero,
      natDegree_mul hU.ne_zero hdet, natDegree_eq_zero_of_isUnit hU,
      natDegree_eq_zero_of_isUnit hV, zero_add, add_zero]
  have hrank (t : K) : (M.map (eval₂RingHom ρ t)).rank =
      (Finset.univ.filter fun j => (d j).eval₂ ρ t ≠ 0).card := by
    let e := eval₂RingHom ρ t
    have hdiag : U.map e * M.map e * V.map e = diagonal (fun j => e (d j)) := by
      simpa only [Matrix.map_mul, diagonal_map (map_zero e)] using
        congrArg (fun N : Matrix (Fin n) (Fin n) R[X] => N.map e) hSmith
    have hU' : IsUnit (U.map e).det := e.map_det U ▸ hU.map e
    have hV' : IsUnit (V.map e).det := e.map_det V ▸ hV.map e
    change (M.map e).rank = _
    rw [← rank_mul_eq_right_of_isUnit_det _ _ hU',
      ← rank_mul_eq_left_of_isUnit_det _ _ hV', hdiag, rank_diagonal, Fintype.card_subtype]
    rfl
  have hzero_of_le (t : K) {i j : Fin n} (hij : i ≤ j) (hi : (d i).eval₂ ρ t = 0) :
      (d j).eval₂ ρ t = 0 :=
    eval₂_eq_zero_of_dvd_of_eval₂_eq_zero ρ t (hdvd hij) hi
  -- The index given by the lower rank separates vanishing and nonvanishing factors.
  let i : Fin n :=
    ⟨(M.map (eval₂RingHom ρ a)).rank, hlow.trans_le (Nat.sub_le _ _)⟩
  have ha : (d i).eval₂ ρ a = 0 := by
    by_contra hai
    have hsubset : Finset.Iic i ⊆ Finset.univ.filter (fun j => (d j).eval₂ ρ a ≠ 0) := by
      intro j hj
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, fun hz => hai (hzero_of_le a (Finset.mem_Iic.mp hj) hz)⟩
    have h := Finset.card_le_card hsubset
    rw [Fin.card_Iic, ← hrank a] at h
    exact (Nat.not_succ_le_self i.val) h
  have hb : (d i).eval₂ ρ b ≠ 0 := by
    intro hbi
    have hsubset : Finset.univ.filter (fun j => (d j).eval₂ ρ b ≠ 0) ⊆ Finset.Iio i := by
      intro j hj
      refine Finset.mem_Iio.mpr (lt_of_not_ge fun hij => ?_)
      exact (Finset.mem_filter.mp hj).2 (hzero_of_le b hij hbi)
    have h := Finset.card_le_card hsubset
    rw [← hrank b, Fin.card_Iio] at h
    exact (not_le_of_gt hdrop) h
  have hpos : 1 ≤ (d i).natDegree := by
    by_contra h
    have hconst := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h)
    rw [hconst, eval₂_C] at ha hb
    exact hb ha
  -- Divisibility propagates the positive degree to the whole final interval.
  have htail : n - i.val ≤ ∑ j, (d j).natDegree := calc
    n - i.val = ∑ _j ∈ Finset.Ici i, (1 : ℕ) := by simp
    _ ≤ ∑ j ∈ Finset.Ici i, (d j).natDegree :=
      Finset.sum_le_sum fun j hj =>
        hpos.trans (natDegree_le_of_dvd (hdvd (Finset.mem_Ici.mp hj)) (hnonzero j))
    _ ≤ ∑ j, (d j).natDegree :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
  rw [hdegree] at htail
  have hlow' : i.val < n - M.det.natDegree := hlow
  exact (not_le_of_gt (Nat.lt_sub_iff_add_lt'.mp hlow')) (Nat.sub_le_iff_le_add.mp htail)

end Matrix
