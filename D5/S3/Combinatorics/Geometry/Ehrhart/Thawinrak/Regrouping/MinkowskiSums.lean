/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Regrouping/MinkowskiSums
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Minkowski Sums for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.EhrhartPolynomial
import D5.S3.Combinatorics.Geometry.Ehrhart.ThawinrakMagicPositivity

set_option autoImplicit false

open Finset Polynomial ThawinrakCycles
open scoped BigOperators Pointwise

namespace ThawinrakRegroup

open D5.S3.Combinatorics.Geometry.Ehrhart.ThawinrakMagicPositivity (polytope trimmed)
open D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup (ehrhart)
open D5.S3.Combinatorics.Geometry.Ehrhart.ThawinrakMagicPositivity (ehrhart_eq_card_hall dilate_polytope hall incident)

variable {n : ℕ} {A : Type} [Fintype A] [DecidableEq A]

/-- The repository's actual Minkowski sum with unit principal weights. -/
noncomputable def graphPolytope (N : Fin n ⊕ A → Finset (Fin n)) (v : A → ℕ) :
    Set (Fin n → ℝ) :=
  let e := Fintype.equivFin (Fin n ⊕ A)
  polytope (N ∘ e.symm) (dilatedWeights v 1 ∘ e.symm)

omit [DecidableEq A] in
/-- Dilation distributes through the principal and auxiliary Minkowski summands. -/
theorem graphPolytope_dilate_sum (N : Fin n ⊕ A → Finset (Fin n)) (v : A → ℕ) (t : ℕ) :
    (t : ℝ) • graphPolytope N v =
      (∑ i : Fin n, (t : ℝ) • trimmed (N (.inl i))) +
        ∑ j : A, ((v j * t : ℕ) : ℝ) • trimmed (N (.inr j)) := by
  let e := Fintype.equivFin (Fin n ⊕ A)
  rw [graphPolytope, dilate_polytope, polytope]
  calc
    _ = ∑ l : Fin n ⊕ A, (dilatedWeights v t l : ℝ) • trimmed (N l) := by
      refine Fintype.sum_equiv e.symm _ _ fun i => ?_
      change ((t * dilatedWeights v 1 (e.symm i) : ℕ) : ℝ) • trimmed (N (e.symm i)) =
        (dilatedWeights v t (e.symm i) : ℝ) • trimmed (N (e.symm i))
      rcases e.symm i with j | j <;> simp [dilatedWeights, Nat.mul_comm]
    _ = _ := by
      rw [Fintype.sum_sum_type]
      rfl

omit [DecidableEq A] in
theorem actual_ehrhart (N : Fin n ⊕ A → Finset (Fin n)) (v : A → ℕ) (t : ℕ) :
    ehrhart (graphPolytope N v) t =
      Nat.card {x : Fin n → ℕ // Capacity N (dilatedWeights v t) x} := by
  classical
  let e := Fintype.equivFin (Fin n ⊕ A)
  rw [graphPolytope, ehrhart_eq_card_hall]
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight (fun x => ?_)
  unfold hall Capacity incident
  apply forall_congr'
  intro J
  have hsum :
      (∑ i ∈ univ.filter (fun i => ∃ j ∈ J, j ∈ (N ∘ e.symm) i),
          t * (dilatedWeights v 1 ∘ e.symm) i) =
        ∑ i ∈ univ.filter (fun i => ∃ j ∈ J, j ∈ N i), dilatedWeights v t i := by
    apply sum_equiv e.symm
    · simp
    · intro i hi
      change t * dilatedWeights v 1 (e.symm i) = dilatedWeights v t (e.symm i)
      rcases e.symm i with k | j <;> simp [dilatedWeights, Nat.mul_comm]
  apply Iff.of_eq
  apply congrArg (fun q : ℕ => (∑ j ∈ J, x j) ≤ q)
  refine hsum.trans (sum_congr ?_ (fun _ _ => rfl))
  ext i
  simp only [mem_filter, mem_univ, true_and]

theorem ehrhartPolynomial_counts_actual (N : Fin n ⊕ A → Finset (Fin n)) (hN : Diagonal N)
    (v : A → ℕ) (postnikov14 : Postnikov14) (t : ℕ) :
    (ehrhartPolynomial N v).eval (t : ℚ) = (ehrhart (graphPolytope N v) t : ℚ) := by
  rw [actual_ehrhart, eval_ehrhartPolynomial N hN v t postnikov14]

end ThawinrakRegroup
