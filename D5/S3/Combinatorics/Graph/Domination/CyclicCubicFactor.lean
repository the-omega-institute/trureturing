/- GID: D5/S3/Combinatorics/Graph/Domination/CyclicCubicFactor
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Domination/CyclicCubicFactor
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: A connected nine-vertex graph realizes a cubic factor with cyclic Galois group. -/

import D5.S3.Combinatorics.Graph.Domination.LeafSupportJoin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.ITauto

/-! # A cyclic cubic factor of a domination polynomial

The graph has vertex set `Fin 9`. Partition its dominating sets by membership of
the leaf supports 7 and 8. Forced vertices and independent subset choices give
four generating functions in `X` and `1 + X`. Over the rationals their sum is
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

private theorem hits_insert {V : Type*} [DecidableEq V] (s A : Finset V) (a : V) :
    (s ∩ insert a A).Nonempty ↔ a ∈ s ∨ (s ∩ A).Nonempty := by
  simp only [Finset.Nonempty, mem_inter, mem_insert, and_or_left, exists_or,
    exists_eq_right]

private theorem hits_singleton {V : Type*} [DecidableEq V] (s : Finset V) (a : V) :
    (s ∩ {a}).Nonempty ↔ a ∈ s := by
  simp only [Finset.Nonempty, mem_inter, mem_singleton, exists_eq_right]

private def closedNeighbors (v : Fin 9) : Finset (Fin 9) :=
  match v.val with
  | 0 => {0, 5, 6, 7}
  | 1 => {1, 6, 7, 8}
  | 2 => {2, 7}
  | 3 => {3, 8}
  | 4 => {4, 8}
  | 5 => {0, 5, 7, 8}
  | 6 => {0, 1, 6, 8}
  | 7 => {0, 1, 2, 5, 7}
  | _ => {1, 3, 4, 5, 6, 8}

-- The finite check concerns only incidences of pairs of vertices.
private theorem mem_closedNeighbors (v w : Fin 9) :
    w ∈ closedNeighbors v ↔ w = v ∨ witness.Adj v w := by
  decide +revert

private theorem forall_fin9 (P : Fin 9 → Prop) :
    (∀ v, P v) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7 ∧ P 8 := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  rfl

private theorem dominates_iff_hits_neighbors (s : Finset (Fin 9)) :
    s ∈ domSets witness ↔ ∀ v, (s ∩ closedNeighbors v).Nonempty := by
  rw [mem_domSets]
  change (∀ v : Fin 9, v ∈ s ∨ ∃ w : Fin 9, w ∈ s ∧ witness.Adj v w) ↔ _
  simp only [Finset.Nonempty, mem_inter, mem_closedNeighbors, and_or_left, exists_or,
    exists_eq_right]

-- The support constraints follow from the leaf constraints.
private theorem mem_domSets_witness (s : Finset (Fin 9)) :
    s ∈ domSets witness ↔
      (2 ∈ s ∨ 7 ∈ s) ∧ (3 ∈ s ∨ 8 ∈ s) ∧ (4 ∈ s ∨ 8 ∈ s) ∧
      (0 ∈ s ∨ 5 ∈ s ∨ 6 ∈ s ∨ 7 ∈ s) ∧ (1 ∈ s ∨ 6 ∈ s ∨ 7 ∈ s ∨ 8 ∈ s) ∧
      (0 ∈ s ∨ 5 ∈ s ∨ 7 ∈ s ∨ 8 ∈ s) ∧ (0 ∈ s ∨ 1 ∈ s ∨ 6 ∈ s ∨ 8 ∈ s) := by
  refine (dominates_iff_hits_neighbors s).trans ((forall_fin9 _).trans ?_)
  change ((s ∩ {0, 5, 6, 7}).Nonempty ∧ (s ∩ {1, 6, 7, 8}).Nonempty ∧
    (s ∩ {2, 7}).Nonempty ∧ (s ∩ {3, 8}).Nonempty ∧ (s ∩ {4, 8}).Nonempty ∧
    (s ∩ {0, 5, 7, 8}).Nonempty ∧ (s ∩ {0, 1, 6, 8}).Nonempty ∧
    (s ∩ {0, 1, 2, 5, 7}).Nonempty ∧ (s ∩ {1, 3, 4, 5, 6, 8}).Nonempty) ↔ _
  simp only [hits_insert, hits_singleton]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, _, _⟩
    exact ⟨h2, h3, h4, h0, h1, h5, h6⟩
  · rintro ⟨h2, h3, h4, h0, h1, h5, h6⟩
    refine ⟨h0, h1, h2, h3, h4, h5, h6, ?_, ?_⟩
    · exact h2.elim (fun h => Or.inr (Or.inr (Or.inl h)))
        (fun h => Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact h3.elim (fun h => Or.inr (Or.inl h))
        (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

private def weight {V : Type*} (family : Finset (Finset V)) : ℚ[X] :=
  ∑ s ∈ family, X ^ s.card

private theorem weight_powerset {V : Type*} (A : Finset V) :
    weight A.powerset = (1 + X) ^ A.card := by
  simpa [weight, add_comm] using Finset.sum_pow_mul_eq_add_pow (X : ℚ[X]) 1 A

private theorem weight_nonempty_subsets {V : Type*} (A : Finset V) [DecidableEq V] :
    weight (A.powerset.erase ∅) = (1 + X) ^ A.card - 1 := by
  unfold weight
  apply eq_sub_of_add_eq
  simpa only [card_empty, pow_zero] using
    (sum_erase_add A.powerset (fun s => (X : ℚ[X]) ^ s.card)
      (empty_mem_powerset A)).trans (weight_powerset A)

private def selections {V : Type*} [DecidableEq V] (F A B : Finset V)
    (choicesA choicesB : Finset (Finset V)) : Finset (Finset V) :=
  (F ∪ A ∪ B).powerset.filter
    (fun s => F ⊆ s ∧ s ∩ A ∈ choicesA ∧ s ∩ B ∈ choicesB)

private theorem mem_selections {V : Type*} [DecidableEq V] {F A B s : Finset V}
    {choicesA choicesB : Finset (Finset V)} :
    s ∈ selections F A B choicesA choicesB ↔
      s ⊆ F ∪ A ∪ B ∧ F ⊆ s ∧ s ∩ A ∈ choicesA ∧ s ∩ B ∈ choicesB := by
  simp [selections]

private theorem recover_inter {V : Type*} [DecidableEq V] {F A B a b : Finset V}
    (hFA : Disjoint F A) (hAB : Disjoint A B) (ha : a ⊆ A) (hb : b ⊆ B) :
    (F ∪ a ∪ b) ∩ A = a := by
  rw [union_inter_distrib_right, union_inter_distrib_right,
    disjoint_iff_inter_eq_empty.mp hFA, inter_eq_left.mpr ha,
    disjoint_iff_inter_eq_empty.mp (hAB.mono_right hb).symm, empty_union, union_empty]

-- Restriction and union give inverse maps and add cardinalities on the disjoint blocks.
private theorem weight_selections {V : Type*} [DecidableEq V] {F A B : Finset V}
    {choicesA choicesB : Finset (Finset V)}
    (hFA : Disjoint F A) (hFB : Disjoint F B) (hAB : Disjoint A B)
    (hA : ∀ a ∈ choicesA, a ⊆ A) (hB : ∀ b ∈ choicesB, b ⊆ B) :
    weight (selections F A B choicesA choicesB) =
      X ^ F.card * weight choicesA * weight choicesB := by
  have hparts (ab : Finset V × Finset V) (hab : ab ∈ choicesA ×ˢ choicesB) :
      (F ∪ ab.1 ∪ ab.2) ∩ A = ab.1 ∧ (F ∪ ab.1 ∪ ab.2) ∩ B = ab.2 := by
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    exact ⟨recover_inter hFA hAB (hA _ ha) (hB _ hb),
      (by rw [union_right_comm]; exact recover_inter hFB hAB.symm (hB _ hb) (hA _ ha))⟩
  have hsplit (s : Finset V) (hs : s ∈ selections F A B choicesA choicesB) :
      F ∪ (s ∩ A) ∪ (s ∩ B) = s := by
    obtain ⟨hbound, hF, _, _⟩ := mem_selections.mp hs
    ext v
    have hallowed (hv : v ∈ s) := hbound hv
    have hforced (hv : v ∈ F) := hF hv
    simp only [mem_union, mem_inter] at *
    itauto
  unfold weight
  have hproduct :
      (∑ a ∈ choicesA, (X : ℚ[X]) ^ a.card) * (∑ b ∈ choicesB, X ^ b.card) =
      ∑ ab ∈ choicesA ×ˢ choicesB, X ^ ab.1.card * X ^ ab.2.card := by
    rw [sum_product, sum_mul_sum]
  rw [mul_assoc, hproduct, mul_sum]
  refine sum_nbij' (fun s => (s ∩ A, s ∩ B)) (fun ab => F ∪ ab.1 ∪ ab.2) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨_, _, ha, hb⟩ := mem_selections.mp hs
    exact mem_product.mpr ⟨ha, hb⟩
  · intro ab hab
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    obtain ⟨hleft, hright⟩ := hparts ab hab
    exact mem_selections.mpr ⟨union_subset_union (union_subset_union Subset.rfl (hA _ ha))
      (hB _ hb), subset_union_left.trans subset_union_left,
      (by rw [hleft]; exact ha), (by rw [hright]; exact hb)⟩
  · exact hsplit
  · intro ab hab
    obtain ⟨ha, hb⟩ := hparts ab hab
    exact Prod.ext ha hb
  · intro s hs
    have hFA' : Disjoint F (s ∩ A) := hFA.mono_right inter_subset_right
    have hFB' : Disjoint (F ∪ (s ∩ A)) (s ∩ B) :=
      disjoint_union_left.mpr ⟨hFB.mono_right inter_subset_right,
        hAB.mono inter_subset_right inter_subset_right⟩
    conv_lhs => rw [← hsplit s hs, card_union_of_disjoint hFB', card_union_of_disjoint hFA']
    simp [pow_add, mul_assoc]

private theorem mem_nonempty_subsets {V : Type*} [DecidableEq V] {A s : Finset V} :
    s ∈ A.powerset.erase ∅ ↔ s ⊆ A ∧ s.Nonempty := by
  rw [mem_erase, mem_powerset, nonempty_iff_ne_empty, and_comm]

private theorem witness_domination_polynomial :
    let t : ℚ[X] := 1 + X
    (domPoly witness).map (algebraMap ℤ ℚ) =
      X^2 * t^7 + X^3 * t^2 * (t^3 - 1) + X^2 * t^3 * (t^3 - 1) + X^3 * (t^2 - 1)^2 := by
  classical
  let t : ℚ[X] := 1 + X
  change _ =
    X^2 * t^7 + X^3 * t^2 * (t^3 - 1) + X^2 * t^3 * (t^3 - 1) + X^3 * (t^2 - 1)^2
  let both := selections {7, 8} {0, 1, 2, 3, 4, 5, 6} ∅
    (powerset {0, 1, 2, 3, 4, 5, 6}) (powerset (∅ : Finset (Fin 9)))
  let only7 := selections {7, 3, 4} {2, 5} {0, 1, 6}
    (powerset ({2, 5} : Finset (Fin 9))) ((powerset {0, 1, 6}).erase ∅)
  let only8 := selections {8, 2} {1, 3, 4} {0, 5, 6}
    (powerset ({1, 3, 4} : Finset (Fin 9))) ((powerset {0, 5, 6}).erase ∅)
  let neither := selections {2, 3, 4} {0, 5} {1, 6}
    ((powerset ({0, 5} : Finset (Fin 9))).erase ∅) ((powerset {1, 6}).erase ∅)
  have coverBoth : ({7, 8} ∪ {0, 1, 2, 3, 4, 5, 6} ∪ ∅ : Finset (Fin 9)) = univ := by decide
  have coverOnly7 : ({7, 3, 4} ∪ {2, 5} ∪ {0, 1, 6} : Finset (Fin 9)) = univ.erase 8 := by decide
  have coverOnly8 : ({8, 2} ∪ {1, 3, 4} ∪ {0, 5, 6} : Finset (Fin 9)) = univ.erase 7 := by decide
  have coverNeither : ({2, 3, 4} ∪ {0, 5} ∪ {1, 6} : Finset (Fin 9)) =
      (univ.erase 7).erase 8 := by decide
  have cases :
      ((domSets witness).filter (7 ∈ ·)).filter (8 ∈ ·) = both ∧
      ((domSets witness).filter (7 ∈ ·)).filter (8 ∉ ·) = only7 ∧
      ((domSets witness).filter (7 ∉ ·)).filter (8 ∈ ·) = only8 ∧
      ((domSets witness).filter (7 ∉ ·)).filter (8 ∉ ·) = neither := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext s <;>
      simp only [both, only7, only8, neither, mem_filter, mem_domSets_witness, mem_selections,
        coverBoth, coverOnly7, coverOnly8, coverNeither, subset_erase, subset_univ,
        insert_subset_iff, singleton_subset_iff, mem_powerset, mem_nonempty_subsets,
        inter_subset_right, hits_insert, hits_singleton, true_and, and_true] <;> itauto
  obtain ⟨hboth, honly7, honly8, hneither⟩ := cases
  have wBoth : weight both = X^2 * t^7 := by
    dsimp only [both]
    rw [weight_selections (by decide) (by decide) (by decide)
      (fun _ h => mem_powerset.mp h) (fun _ h => mem_powerset.mp h)]
    simp only [weight_powerset]
    norm_num [t, Finset.card_insert_of_notMem, Finset.card_singleton]
  have wOnly7 : weight only7 = X^3 * t^2 * (t^3 - 1) := by
    dsimp only [only7]
    rw [weight_selections (by decide) (by decide) (by decide)
      (fun _ h => mem_powerset.mp h) (fun _ h => (mem_nonempty_subsets.mp h).1)]
    norm_num [t, weight_powerset, weight_nonempty_subsets, Finset.card_insert_of_notMem,
      Finset.card_singleton]
  have wOnly8 : weight only8 = X^2 * t^3 * (t^3 - 1) := by
    dsimp only [only8]
    rw [weight_selections (by decide) (by decide) (by decide)
      (fun _ h => mem_powerset.mp h) (fun _ h => (mem_nonempty_subsets.mp h).1)]
    norm_num [t, weight_powerset, weight_nonempty_subsets, Finset.card_insert_of_notMem,
      Finset.card_singleton]
  have wNeither : weight neither = X^3 * (t^2 - 1)^2 := by
    dsimp only [neither]
    rw [weight_selections (by decide) (by decide) (by decide)
      (fun _ h => (mem_nonempty_subsets.mp h).1) (fun _ h => (mem_nonempty_subsets.mp h).1)]
    norm_num [t, weight_nonempty_subsets, Finset.card_insert_of_notMem, Finset.card_singleton,
      pow_two, mul_assoc]
  have hpartition (family : Finset (Finset (Fin 9))) (v : Fin 9) :
      weight family = weight (family.filter (v ∈ ·)) + weight (family.filter (v ∉ ·)) :=
    (sum_filter_add_sum_filter_not family (v ∈ ·) (fun s => (X : ℚ[X]) ^ s.card)).symm
  rw [domPoly, Polynomial.map_sum]
  simp only [Polynomial.map_pow, Polynomial.map_X]
  change weight (domSets witness) = _
  rw [hpartition _ 7, hpartition ((domSets witness).filter (7 ∈ ·)) 8,
    hpartition ((domSets witness).filter (7 ∉ ·)) 8, hboth, honly7, honly8, hneither,
    wBoth, wOnly7, wOnly8, wNeither, ← add_assoc]

private noncomputable def quotient : ℚ[X] :=
  X^2 + 4*X^3 + 7*X^4 + 4*X^5 + X^6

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
