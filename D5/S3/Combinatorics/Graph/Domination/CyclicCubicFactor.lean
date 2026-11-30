/- GID: D5/S3/Combinatorics/Graph/Domination/CyclicCubicFactor
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Domination/CyclicCubicFactor
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: A connected nine-vertex graph realizes a cubic factor with cyclic Galois group. -/

import D5.S3.Combinatorics.Graph.Domination.LeafSupportJoin
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A cyclic cubic factor of a domination polynomial

The graph has vertex set `Fin 9`. Partitioning its dominating sets by cardinality gives
the coefficients of its domination polynomial. Over the rationals the polynomial is
divisible by `X ^ 3 + 5 * X ^ 2 + 6 * X + 1`. The rational-root test gives irreducibility.
Adjoining one root splits this cubic, so its splitting field has degree three.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Domination.CyclicCubicFactor

open Polynomial Finset
open D5.S3.Combinatorics.Graph.DominatingSetAverage (domSets mem_domSets)
open D5.S3.Combinatorics.Graph.Domination.LeafSupportJoin (domPoly)

noncomputable section

private def cubic {R : Type*} [Ring R] : R[X] :=
  X ^ 3 + (C 5 * X ^ 2 + C 6 * X + C 1)

private def g : ℚ[X] := cubic

private theorem gZmap : (cubic : ℤ[X]).map (algebraMap ℤ ℚ) = g := by
  unfold g cubic
  rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_add,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C]
  simp only [map_ofNat, map_one]

private theorem cubic_tail_degree {R : Type*} [Ring R] [Nontrivial R] :
    (C 5 * X ^ 2 + C 6 * X + C 1 : R[X]).degree < 3 := by
  apply lt_of_le_of_lt (degree_add_le _ _)
  simp only [max_lt_iff]
  constructor
  · apply lt_of_le_of_lt (degree_add_le _ _)
    simp only [max_lt_iff]
    constructor
    · exact (degree_C_mul_X_pow_le 2 (5 : R)).trans_lt (by decide)
    · exact (degree_C_mul_X_le (6 : R)).trans_lt (by decide)
  · simp

private theorem cubic_monic {R : Type*} [Ring R] [Nontrivial R] : (cubic : R[X]).Monic :=
  monic_X_pow_add (n := 3) cubic_tail_degree

private theorem g_degree : g.natDegree = 3 := by
  change (cubic : ℚ[X]).natDegree = 3
  exact (degree_eq_iff_natDegree_eq_of_pos (by decide : 0 < 3)).mp
    (degree_add_eq_left_of_degree_lt (cubic_tail_degree.trans_eq (degree_X_pow 3).symm) |>.trans
      (degree_X_pow 3))

private theorem g_monic : g.Monic := cubic_monic

private theorem g_irreducible : Irreducible g := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · simp [g_degree]
  intro r hr
  have hrZ : aeval r (cubic : ℤ[X]) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, gZmap]
    exact hr
  obtain ⟨z, hz⟩ := isInteger_of_is_root_of_monic (cubic_monic (R := ℤ)) hrZ
  have heval : (cubic : ℤ[X]).IsRoot z := by
    rw [IsRoot.def]
    rw [← hz] at hr
    rw [IsRoot.def, ← gZmap, ← eval₂_eq_eval_map, eval₂_hom] at hr
    exact (algebraMap ℤ ℚ).injective_int (by simpa only [map_zero] using hr)
  have hdvd : z ∣ (1 : ℤ) := by
    have h := dvd_term_of_isRoot_of_dvd_terms (p := z) 0 heval
      (fun j hj => dvd_mul_of_dvd_right (dvd_pow_self z hj) _)
    simpa [cubic, coeff_add, coeff_mul] using h
  obtain ⟨w, hw⟩ := hdvd
  rcases (Int.eq_one_or_neg_one_of_mul_eq_one' hw.symm) with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
    norm_num [cubic, IsRoot.def] at heval

private local instance : Fact (Irreducible g) := ⟨g_irreducible⟩

private theorem g_factorization :
    g.map (algebraMap ℚ (AdjoinRoot g)) =
      (X - C (AdjoinRoot.root g)) *
      (X - C (-(AdjoinRoot.root g + 2)^2)) *
      (X - C ((AdjoinRoot.root g)^2 + 3 * AdjoinRoot.root g - 1)) := by
  let r := AdjoinRoot.root g
  let b := -(r + 2)^2
  let c := r^2 + 3*r - 1
  change _ = (X - C r) * (X - C b) * (X - C c)
  have hroot : aeval (AdjoinRoot.root g) g = 0 :=
    (AdjoinRoot.aeval_eq (f := g) g).trans AdjoinRoot.mk_self
  have hr : r^3 + 5*r^2 + 6*r + 1 = 0 := by
    change aeval r (cubic : ℚ[X]) = 0 at hroot
    simpa only [cubic, map_add, map_mul, map_pow, map_one, aeval_X, aeval_C, map_ofNat,
      add_assoc] using hroot
  have hsum : r + b + c = -5 := by dsimp [b,c]; ring
  have hpair : r*b + r*c + b*c = 6 := by
    dsimp [b,c]
    linear_combination (-2-r) * hr
  have hprod : r*b*c = -1 := by
    dsimp [b,c]
    linear_combination (1-2*r-r^2) * hr
  calc
    _ = X^3 - C (r+b+c) * X^2 + C (r*b+r*c+b*c) * X - C (r*b*c) := by
      rw [hsum, hpair, hprod]
      change (cubic : ℚ[X]).map _ = _
      unfold cubic
      rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_add,
        Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C]
      simp only [map_ofNat, map_one, map_neg]
      ring
    _ = _ := by simp only [map_add, map_mul]; ring

private theorem g_splitting : IsSplittingField ℚ (AdjoinRoot g) g := by
  constructor
  · rw [g_factorization, mul_assoc]
    rw [splits_X_sub_C_mul_iff, splits_X_sub_C_mul_iff]
    exact Splits.X_sub_C _
  · have h : ({AdjoinRoot.root g} : Set (AdjoinRoot g)) ⊆ ↑(g.rootSet (AdjoinRoot g)) := by
      rw [Set.singleton_subset_iff, mem_rootSet']
      exact ⟨(g_monic.map _).ne_zero,
        (AdjoinRoot.aeval_eq (f := g) g).trans AdjoinRoot.mk_self⟩
    exact top_unique (AdjoinRoot.adjoinRoot_eq_top (f := g) ▸ Algebra.adjoin_mono h)

private theorem g_galois_card : Nat.card g.Gal = 3 := by
  let := g_splitting
  let e := IsSplittingField.algEquiv (AdjoinRoot g) g
  rw [Gal.card_of_separable (PerfectField.separable_of_irreducible g_irreducible),
    ← e.toLinearEquiv.finrank_eq]
  exact finrank_quotient_span_eq_natDegree.trans g_degree

private theorem g_galois_cyclic : IsCyclic g.Gal := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact isCyclic_of_prime_card g_galois_card


private def edges : List (Fin 9 × Fin 9) :=
  [(0,5), (0,6), (0,7), (1,6), (1,7), (1,8), (2,7), (3,8), (4,8), (5,7), (5,8), (6,8)]

private def witness : SimpleGraph (Fin 9) where
  Adj i j := (i,j) ∈ edges ∨ (j,i) ∈ edges
  symm := ⟨by intro i j h; exact h.symm⟩
  loopless := ⟨by decide⟩

private instance witnessDecAdj (i j : Fin 9) : Decidable (witness.Adj i j) :=
  inferInstanceAs (Decidable ((i,j) ∈ edges ∨ (j,i) ∈ edges))

private theorem witness_connected : witness.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, ?_⟩
  have edge (i j : Fin 9) (h : witness.Adj i j) : witness.Reachable i j := h.reachable
  have r5 := edge 0 5 (by decide)
  have r6 := edge 0 6 (by decide)
  have r7 := edge 0 7 (by decide)
  have r1 := r6.trans (edge 6 1 (by decide))
  have r8 := r1.trans (edge 1 8 (by decide))
  intro v
  fin_cases v
  · exact SimpleGraph.Reachable.refl _
  · exact r1
  · exact r7.trans (edge 7 2 (by decide))
  · exact r8.trans (edge 8 3 (by decide))
  · exact r8.trans (edge 8 4 (by decide))
  · exact r5
  · exact r6
  · exact r7
  · exact r8

private abbrev Dominates (s : Finset (Fin 9)) : Prop :=
  ∀ v : Fin 9, v ∈ s ∨ ∃ w : Fin 9, w ∈ s ∧ witness.Adj v w

private def dominatingSets : Finset (Finset (Fin 9)) :=
  univ.powerset.filter Dominates

private theorem dominatingSets_eq : dominatingSets = domSets witness := by
  ext s
  simp only [dominatingSets, mem_filter, mem_powerset, subset_univ, true_and, mem_domSets]
  rfl

private def count (k : ℕ) : ℕ :=
  (dominatingSets.filter (fun s => s.card = k)).card

private def counts : List ℕ := [0, 0, 1, 10, 36, 67, 64, 33, 9, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem count_table (k : Fin 10) : count k = counts[k] := by
  decide +revert +kernel

private noncomputable def quotient : ℚ[X] :=
  X^2 + 4*X^3 + 7*X^4 + 4*X^5 + X^6

private theorem witness_domination_polynomial :
    (domPoly witness).map (algebraMap ℤ ℚ) =
      X^2 + 10*X^3 + 36*X^4 + 67*X^5 + 64*X^6 + 33*X^7 + 9*X^8 + X^9 := by
  rw [domPoly, ← dominatingSets_eq, Polynomial.map_sum]
  simp only [Polynomial.map_pow, Polynomial.map_X]
  have hbound (s : Finset (Fin 9)) (_ : s ∈ dominatingSets) : s.card ∈ range 10 := by
    rw [mem_range]
    exact Nat.lt_succ_of_le (by simpa using s.card_le_univ)
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) hbound]
  have hor (k : ℕ) :
      (∑ s ∈ dominatingSets.filter (fun s => s.card = k), (X : ℚ[X]) ^ s.card) =
        (count k : ℚ[X]) * X^k := by
    calc
      _ = ∑ _s ∈ dominatingSets.filter (fun s => s.card = k), (X : ℚ[X]) ^ k := by
        apply sum_congr rfl
        intro s hs
        rw [(mem_filter.mp hs).2]
      _ = _ := by simp [count, nsmul_eq_mul]
  simp_rw [hor]
  rw [sum_range fun k => (count k : ℚ[X]) * X ^ k]
  simp_rw [count_table]
  norm_num [Fin.sum_univ_succ, counts]
  ring

private theorem witness_factorization :
    (domPoly witness).map (algebraMap ℤ ℚ) = g * quotient := by
  rw [witness_domination_polynomial]
  simp only [g, cubic, C_ofNat, map_one]
  unfold quotient
  ring

private theorem witness_dvd : g ∣ (domPoly witness).map (algebraMap ℤ ℚ) :=
  ⟨quotient, witness_factorization⟩

/-- A connected nine-vertex graph has a monic irreducible cubic factor of its domination
polynomial whose splitting-field Galois group is cyclic of order three. -/
theorem cyclic_cubic_factor_of_connected_nine_vertex_graph :
    ∃ (G : SimpleGraph (Fin 9)) (p : ℚ[X]), G.Connected ∧ p.Monic ∧ p.natDegree = 3 ∧
      Irreducible p ∧ p ∣ (domPoly G).map (algebraMap ℤ ℚ) ∧
      Nat.card p.Gal = 3 ∧ IsCyclic p.Gal :=
  ⟨witness, g, witness_connected, g_monic, g_degree, g_irreducible, witness_dvd,
    g_galois_card, g_galois_cyclic⟩


end
end D5.S3.Combinatorics.Graph.Domination.CyclicCubicFactor
