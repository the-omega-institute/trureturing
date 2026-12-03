/- GID: D5/S3/Combinatorics/Graph/Coloring/SikoraCollapseTransfer
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/SikoraCollapseTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: At the chromatic cap, bounded coefficient existence transfers between a multipartite graph and its collapse. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Ring

/-!
# Finite grids and the complete multipartite collapse
-/

namespace D5.S3.Combinatorics.Graph.Coloring.SikoraCollapseTransfer

namespace GridCoefficient

open scoped BigOperators

attribute [local instance] Classical.decEq

/-- The denominator of the Lagrange basis polynomial at the node x. -/
private def denominator (S : Finset ℚ) (x : ℚ) : ℚ :=
  ∏ y ∈ S.erase x, (x - y)

private theorem sum_pow_div_denominator (S : Finset ℚ) (k : ℕ) (hk : k < S.card) :
    (∑ x ∈ S, x ^ k / denominator S x) = if S.card - 1 = k then 1 else 0 := by
  have hdegree : (Polynomial.X ^ k : Polynomial ℚ).degree < S.card := by
    rw [Polynomial.degree_X_pow]
    exact_mod_cast hk
  have hinj : Set.InjOn (id : ℚ → ℚ) (↑S : Set ℚ) := fun _ _ _ _ h => h
  simpa only [denominator, id, Polynomial.eval_X_pow, Polynomial.coeff_X_pow] using
    (Lagrange.coeff_eq_sum hinj hdegree).symm

variable {V : Type*} [Fintype V]

/-- The exponent vector taking the same value in every coordinate. -/
private noncomputable def constantExponent (d : ℕ) : V →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => d)

private theorem eq_constantExponent_of_le {a : V →₀ ℕ} {d : ℕ}
    (hcap : a.sum (fun _ e => e) ≤ Fintype.card V * d) (hlower : ∀ i, d ≤ a i) :
    a = constantExponent d := by
  classical
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hcap
  apply Finsupp.ext
  intro i
  change a i = d
  apply le_antisymm _ (hlower i)
  by_contra! hlt
  have hsum : (∑ _ : V, d) < ∑ j : V, a j :=
    Finset.sum_lt_sum (fun j _ => hlower j) ⟨i, Finset.mem_univ i, hlt⟩
  have hconst : (∑ _ : V, d) = Fintype.card V * d := by
    rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
  exact (not_lt_of_ge hcap) (hconst ▸ hsum)

private theorem coeff_monomial_eq_grid_sum
    (S : Finset ℚ) (hS : S.Nonempty) (a : V →₀ ℕ) (c : ℚ)
    (hcap : a.sum (fun _ e => e) ≤ Fintype.card V * (S.card - 1)) :
    (MvPolynomial.monomial a c).coeff (constantExponent (S.card - 1)) =
      ∑ x ∈ Fintype.piFinset (fun _ : V => S),
        MvPolynomial.eval x (MvPolynomial.monomial a c) /
          (∏ i : V, denominator S (x i)) := by
  classical
  let d := S.card - 1
  have hd : d < S.card := Nat.sub_lt (Finset.card_pos.mpr hS) (by decide)
  have hfactor :
      (∑ x ∈ Fintype.piFinset (fun _ : V => S),
        MvPolynomial.eval x (MvPolynomial.monomial a c) /
          (∏ i : V, denominator S (x i))) =
        c * ∏ i : V, ∑ t ∈ S, t ^ a i / denominator S t := by
    rw [← Finset.sum_prod_piFinset, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib, mul_assoc]
  rw [hfactor, MvPolynomial.coeff_monomial]
  change (if a = constantExponent d then c else 0) = _
  by_cases h : ∃ i, a i < d
  · obtain ⟨i, hi⟩ := h
    have hne : a ≠ constantExponent d := by
      intro heq
      have he := DFunLike.congr_fun heq i
      change a i = d at he
      exact (ne_of_lt hi) he
    have hzero : (∑ t ∈ S, t ^ a i / denominator S t) = 0 := by
      rw [sum_pow_div_denominator S (a i) (hi.trans hd)]
      exact ite_eq_right (ne_of_gt hi)
    rw [ite_eq_right hne, Finset.prod_eq_zero (Finset.mem_univ i) hzero, mul_zero]
  · have heq : a = constantExponent d :=
      eq_constantExponent_of_le hcap (fun i => Nat.le_of_not_gt (fun hi => h ⟨i, hi⟩))
    subst a
    rw [ite_eq_left rfl]
    have hone : (∑ t ∈ S, t ^ d / denominator S t) = 1 := by
      rw [sum_pow_div_denominator S d hd, ite_eq_left rfl]
    change c = c * ∏ _ : V, ∑ t ∈ S, t ^ d / denominator S t
    simp only [hone, Finset.prod_const_one, mul_one]

/-- The coefficient at the constant exponent S.card - 1 from evaluations on the finite grid. -/
private theorem coeff_eq_grid_sum (S : Finset ℚ) (hS : S.Nonempty) (P : MvPolynomial V ℚ)
    (hcap : P.totalDegree ≤ Fintype.card V * (S.card - 1)) :
    P.coeff (constantExponent (S.card - 1)) =
      ∑ x ∈ Fintype.piFinset (fun _ : V => S),
        MvPolynomial.eval x P / (∏ i : V, denominator S (x i)) := by
  classical
  conv_lhs => rw [P.as_sum, MvPolynomial.coeff_sum]
  calc
    _ = ∑ a ∈ P.support, ∑ x ∈ Fintype.piFinset (fun _ : V => S),
          MvPolynomial.eval x (MvPolynomial.monomial a (P.coeff a)) /
            (∏ i : V, denominator S (x i)) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact coeff_monomial_eq_grid_sum S hS a (P.coeff a)
        ((MvPolynomial.le_totalDegree ha).trans hcap)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← map_sum, ← P.as_sum]

end GridCoefficient

namespace ProperGridColors

open scoped BigOperators

variable {I C : Type*} {m : I → ℕ}

/-- A colouring of the complete multipartite graph, expressed on ordinary grid assignments. -/
private def Proper (c : (Σ i, Fin (m i)) → C) : Prop :=
  ∀ ⦃v w : Σ i, Fin (m i)⦄, v.1 ≠ w.1 → c v ≠ c w

variable [Fintype I] [Fintype C]

/-- Restrict a proper assignment to vertex zero in each part.
The inverse assigns the part's colour to every vertex of that part. -/
private noncomputable def equiv (hm : ∀ i, 0 < m i) (hcard : Fintype.card C = Fintype.card I) :
    {c : (Σ i, Fin (m i)) → C // Proper c} ≃ (I ≃ C) := by
  let rep (i : I) : Σ i, Fin (m i) := ⟨i, ⟨0, hm i⟩⟩
  let restrict (c : {c : (Σ i, Fin (m i)) → C // Proper c}) : I ≃ C :=
    Equiv.ofBijective (fun i => c.val (rep i)) <| by
      apply (Fintype.bijective_iff_injective_and_card _).2
      refine ⟨?_, hcard.symm⟩
      intro i j hij
      by_contra hne
      exact c.property (v := rep i) (w := rep j) hne hij
  refine
    { toFun := restrict
      invFun := fun e => ⟨fun v => e v.1, by
        intro v w hne heq
        exact hne (e.injective heq)⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro c
    apply Subtype.ext
    funext v
    change restrict c v.1 = c.val v
    obtain ⟨i, hi⟩ := (restrict c).surjective (c.val v)
    have heq : i = v.1 := by
      by_contra hne
      exact c.property (v := rep i) (w := v) hne hi
    simpa only [heq] using hi
  · intro e
    exact Equiv.ext fun _ => rfl

/-- A product of colour weights over the vertices factors as one power per part. -/
private theorem prod_eq_prod_pow {M : Type*} [CommMonoid M] (hm : ∀ i, 0 < m i)
    (hcard : Fintype.card C = Fintype.card I)
    (c : {c : (Σ i, Fin (m i)) → C // Proper c}) (f : C → M) :
    (∏ v, f (c.val v)) = ∏ i, f (equiv hm hcard c i) ^ m i := by
  let e := equiv hm hcard
  calc
    (∏ v, f (c.val v)) = ∏ v, f ((e.symm (e c)).val v) := by
      rw [e.symm_apply_apply]
    _ = ∏ i, f (e c i) ^ m i := by
      change (∏ v : Σ i, Fin (m i), f (e c v.1)) = _
      rw [Fintype.prod_sigma]
      simp

end ProperGridColors

section CollapseWeights

open scoped BigOperators

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- The pairs of parts in increasing order. -/
def upperPairs : Finset (I × I) :=
  Finset.univ.filter fun p => p.1 < p.2

/-- The grid denominator at the node of part `i`. -/
private def D (x : I → ℚ) (i : I) : ℚ :=
  ∏ j ∈ Finset.univ.erase i, (x i - x j)

/-- The product with one difference for each pair of vertices in distinct parts. -/
private def P (m : I → ℕ) (x : I → ℚ) : ℚ :=
  ∏ p ∈ upperPairs, (x p.1 - x p.2) ^ (m p.1 * m p.2)

/-- The product with the exponents after collapsing the parts. -/
private def C (m : I → ℕ) (x : I → ℚ) : ℚ :=
  ∏ p ∈ upperPairs, (x p.1 - x p.2) ^ ((m p.1 - 1) * (m p.2 - 1) + 1)

/-- The sign depends on the sizes and order of the parts. -/
private def collapseSign (m : I → ℕ) : ℚ :=
  ∏ p ∈ upperPairs, (-1 : ℚ) ^ (m p.2 - 1)

private theorem prod_ordered_ne {M : Type*} [CommMonoid M] (f : I → I → M) :
    (∏ i : I, ∏ j ∈ Finset.univ.erase i, f i j) =
      ∏ p ∈ upperPairs, (f p.1 p.2 * f p.2 p.1) := by
  classical
  let offDiagonal : Finset (I × I) := Finset.univ.filter fun p => p.1 ≠ p.2
  let lowerPairs : Finset (I × I) := Finset.univ.filter fun p => p.2 < p.1
  have herase (i : I) : Finset.univ.erase i = Finset.univ.filter (fun j => i ≠ j) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true, true_and]
    exact ne_comm
  have hflatten :
      (∏ i : I, ∏ j ∈ Finset.univ.erase i, f i j) =
        ∏ p ∈ offDiagonal, f p.1 p.2 := by
    simp only [herase, offDiagonal, Finset.prod_filter, ← Finset.univ_product_univ,
      Finset.prod_product]
  have hsplit : upperPairs ∪ lowerPairs = offDiagonal := by
    ext p
    simp only [upperPairs, lowerPairs, offDiagonal, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, lt_or_lt_iff_ne]
  have hdisjoint : Disjoint (upperPairs : Finset (I × I)) lowerPairs := by
    refine Finset.disjoint_left.mpr ?_
    intro p hu hl
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hu).2
    have hgt : p.2 < p.1 := (Finset.mem_filter.mp hl).2
    exact (not_lt_of_gt hlt) hgt
  have hswap :
      (∏ p ∈ lowerPairs, f p.1 p.2) = ∏ p ∈ upperPairs, f p.2 p.1 := by
    refine Finset.prod_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simpa [upperPairs, lowerPairs] using hp
    · intro p hp
      simpa [upperPairs, lowerPairs] using hp
    · intro p _
      exact Prod.swap_swap p
    · intro p _
      exact Prod.swap_swap p
    · intro p _
      rfl
  rw [hflatten, ← hsplit, Finset.prod_union hdisjoint, hswap, Finset.prod_mul_distrib]

/-- Combine the two ordered differences belonging to each increasing pair. -/
private theorem denominator_product (x : I → ℚ) (m : I → ℕ) :
    (∏ i : I, D x i ^ m i) =
      ∏ p ∈ upperPairs, ((x p.1 - x p.2) ^ m p.1 * (x p.2 - x p.1) ^ m p.2) := by
  simpa only [D, Finset.prod_pow] using
    (prod_ordered_ne fun i j => (x i - x j) ^ m i)

private theorem pair_weight (d : ℚ) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    d ^ (a * b) * (d * (-d)) =
      ((-1 : ℚ) ^ (b - 1) * d ^ ((a - 1) * (b - 1) + 1)) * (d ^ a * (-d) ^ b) := by
  have hexponent : a * b + 2 = ((a - 1) * (b - 1) + 1) + (a + b) := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    ring
  have hsign : (-1 : ℚ) ^ (b - 1) * (-1) ^ b = -1 := by
    rw [← pow_add, show b - 1 + b = 2 * (b - 1) + 1 by omega, pow_add, pow_mul]
    norm_num
  symm
  calc
    _ = ((-1 : ℚ) ^ (b - 1) * (-1) ^ b) *
        (d ^ ((a - 1) * (b - 1) + 1) * (d ^ a * d ^ b)) := by
          rw [show -d = (-1 : ℚ) * d by simp, mul_pow]
          ring
    _ = d ^ (a * b) * (d * (-d)) := by
          rw [hsign, ← pow_add, ← pow_add, ← hexponent, pow_add, pow_succ, pow_one]
          ring

private theorem D_ne_zero (x : I → ℚ) (hx : Function.Injective x) (i : I) :
    D x i ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hj).1 (hx h).symm

/-- Cancel the grid denominators after collapsing positive-sized parts.

The identity includes empty and one-part families, and parts of size one. -/
private theorem grid_weight_cancellation
    (m : I → ℕ) (hm : ∀ i, 0 < m i) (x : I → ℚ) (hx : Function.Injective x) :
    P m x / (∏ i : I, D x i ^ m i) =
      (C m x / (∏ i : I, D x i)) * collapseSign m := by
  have hweighted : (∏ i : I, D x i ^ m i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (D_ne_zero x hx i)
  have hunweighted : (∏ i : I, D x i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => D_ne_zero x hx i
  have hunweighted_product :
      (∏ i : I, D x i) =
        ∏ p ∈ upperPairs, ((x p.1 - x p.2) * (x p.2 - x p.1)) := by
    simpa only [pow_one] using denominator_product x (fun _ => 1)
  rw [mul_comm (C m x / _) (collapseSign m), ← mul_div_assoc,
    div_eq_div_iff hweighted hunweighted, denominator_product, hunweighted_product]
  unfold P C collapseSign
  simp only [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  rw [show x p.2 - x p.1 = -(x p.1 - x p.2) by ring]
  exact pair_weight _ _ _ (hm p.1) (hm p.2)

end CollapseWeights

section CollapseTransfer

open scoped BigOperators
open MvPolynomial

variable {I : Type*} [Fintype I] [LinearOrder I]

abbrev Vertex (m : I → ℕ) := Σ i, Fin (m i)

noncomputable def graph (m : I → ℕ) : MvPolynomial (Vertex m) ℚ :=
  ∏ p ∈ (upperPairs : Finset (I × I)),
    ∏ u : Fin (m p.1), ∏ v : Fin (m p.2),
      (X ⟨p.1, u⟩ - X ⟨p.2, v⟩)

noncomputable def collapsed (m : I → ℕ) : MvPolynomial I ℚ :=
  ∏ p ∈ (upperPairs : Finset (I × I)),
    (X p.1 - X p.2) ^ ((m p.1 - 1) * (m p.2 - 1) + 1)

private noncomputable def partPadding {m : I → ℕ} (b : Vertex m →₀ ℕ) : I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => ∑ u : Fin (m i), b ⟨i,u⟩

private noncomputable def padded {V : Type*} (Q : MvPolynomial V ℚ) (b : V →₀ ℕ) :=
  Q * monomial b 1

private theorem eval_graph_constant (m : I → ℕ) (x : I → ℚ) :
    eval (fun v : Vertex m => x v.1) (graph m) = P m x := by
  simp [graph, P, ← pow_mul, Nat.mul_comm]

private theorem eval_collapsed (m : I → ℕ) (x : I → ℚ) :
    eval x (collapsed m) = C m x := by
  simp [collapsed, C]

private theorem eval_graph_improper (m : I → ℕ) (x : Vertex m → ℚ)
    (hx : ¬ ProperGridColors.Proper x) : eval x (graph m) = 0 := by
  classical
  have h : ∃ v w : Vertex m, v.1 ≠ w.1 ∧ x v = x w := by
    unfold ProperGridColors.Proper at hx
    push Not at hx
    exact hx
  obtain ⟨⟨i,u⟩,⟨j,v⟩,hne,heq⟩ := h
  simp only at hne heq
  have hz (i j : I) (u : Fin (m i)) (v : Fin (m j)) (hlt : i < j)
      (heq : x ⟨i,u⟩ = x ⟨j,v⟩) : eval x (graph m) = 0 := by
    simp only [graph, map_prod, map_sub, eval_X]
    apply Finset.prod_eq_zero (i := (i,j)) (by simp [upperPairs, hlt])
    apply Finset.prod_eq_zero (i := u) (Finset.mem_univ _)
    apply Finset.prod_eq_zero (i := v) (Finset.mem_univ _)
    exact sub_eq_zero.mpr heq
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hz i j u v hlt heq
  · exact hz j i v u hgt heq.symm

private theorem eval_collapsed_noninjective (m : I → ℕ) (x : I → ℚ)
    (hx : ¬ Function.Injective x) : eval x (collapsed m) = 0 := by
  obtain ⟨i,j,heq,hne⟩ := Function.not_injective_iff.mp hx
  have hz (i j : I) (hlt : i < j) (heq : x i = x j) :
      eval x (collapsed m) = 0 := by
    rw [eval_collapsed, C]
    apply Finset.prod_eq_zero (i := (i,j)) (by simp [upperPairs, hlt])
    simp [heq]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hz i j hlt heq
  · exact hz j i hgt heq.symm

private theorem palette_denominator (S : Finset ℚ) (x : I → S)
    (hx : Function.Bijective x) (i : I) :
    GridCoefficient.denominator S (x i : ℚ) = D (fun j => (x j : ℚ)) i := by
  let _ : DecidableEq I := LinearOrder.toDecidableEq
  unfold GridCoefficient.denominator D
  symm
  refine Finset.prod_bij (fun j _ => (x j : ℚ)) ?_ ?_ ?_ ?_
  · intro j hj
    refine Finset.mem_erase.mpr ⟨?_, (x j).property⟩
    intro h
    exact (Finset.mem_erase.mp hj).1 (hx.1 (Subtype.ext h))
  · intro j _ k _ h
    exact hx.1 (Subtype.ext h)
  · intro y hy
    obtain ⟨j,hj⟩ := hx.2 ⟨y,(Finset.mem_erase.mp hy).2⟩
    have he : (x j : ℚ) = y := congrArg Subtype.val hj
    exact ⟨j, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hy).1 (by simpa [h] using he.symm), Finset.mem_univ _⟩, he⟩
  · intros
    rfl

private theorem grid_sum_subtype {V : Type*} [Fintype V] [DecidableEq V] (decEq : DecidableEq V) (S : Finset ℚ)
    (f : (V → ℚ) → ℚ) :
    (∑ x ∈ @Fintype.piFinset V decEq _ (fun _ => ℚ) (fun _ => S), f x) =
      ∑ x : V → S, f (fun i => (x i : ℚ)) := by
  classical
  symm
  refine Finset.sum_bij (fun x _ => fun i => (x i : ℚ)) ?_ ?_ ?_ ?_
  · intro x _
    exact (@Fintype.mem_piFinset V decEq _ _ _ _).mpr fun i => (x i).property
  · intro x _ y _ h
    funext i
    exact Subtype.ext (congrFun h i)
  · intro x hx
    exact ⟨fun i => ⟨x i, (@Fintype.mem_piFinset V decEq _ _ _ _).mp hx i⟩, Finset.mem_univ _, rfl⟩
  · intros
    rfl

omit [LinearOrder I] in
private theorem eval_padding_constant {m : I → ℕ} (b : Vertex m →₀ ℕ) (x : I → ℚ) :
    eval (fun v : Vertex m => x v.1) (monomial b 1) =
      eval x (monomial (partPadding b) 1) := by
  rw [eval_monomial, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sigma]
  simp only [one_mul, Finset.prod_pow_eq_pow_sum]
  rfl

private theorem collapseSign_ne_zero (m : I → ℕ) : collapseSign m ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ (by norm_num)

section Grid

attribute [local instance] Classical.propDecidable

private theorem sum_supported {A : Type*} [Fintype A] (p : A → Prop)
    (f : A → ℚ) (hf : ∀ a, ¬ p a → f a = 0) :
    (∑ a, f a) = ∑ a : Subtype p, f a.val := by
  rw [← Finset.sum_subtype (Finset.univ.filter p) (by simp) f, Finset.sum_filter]
  exact Finset.sum_congr rfl fun a _ => by
    by_cases ha : p a
    · simp [ha]
    · simp [ha, hf a ha]

private def gridTerm {V : Type*} [Fintype V] (S : Finset ℚ)
    (Q : MvPolynomial V ℚ) (x : V → ℚ) : ℚ :=
  eval x Q / ∏ i : V, GridCoefficient.denominator S (x i)

private theorem padded_grid_sum (m : I → ℕ) (hm : ∀ i, 0 < m i)
    (S : Finset ℚ) (hS : S.card = Fintype.card I) (b : Vertex m →₀ ℕ) :
    (∑ x ∈ @Fintype.piFinset (Vertex m) (Classical.decEq _) _ (fun _ => ℚ) (fun _ => S), gridTerm S (padded (graph m) b) x) =
      (∑ x ∈ @Fintype.piFinset I (Classical.decEq _) _ (fun _ => ℚ) (fun _ => S),
        gridTerm S (padded (collapsed m) (partPadding b)) x) * collapseSign m := by
  have hc : Fintype.card S = Fintype.card I := (Fintype.card_coe S).trans hS
  let vertexTerm (x : Vertex m → S) := gridTerm S (padded (graph m) b) (fun v => (x v : ℚ))
  let partTerm (x : I → S) :=
    gridTerm S (padded (collapsed m) (partPadding b)) (fun i => (x i : ℚ))
  have hv (x : Vertex m → S) (hx : ¬ ProperGridColors.Proper x) : vertexTerm x = 0 := by
    have h : ¬ ProperGridColors.Proper (fun v => (x v : ℚ)) :=
      fun h => hx (fun _ _ hne heq => h hne (congrArg Subtype.val heq))
    simp [vertexTerm, gridTerm, padded, eval_graph_improper m _ h]
  have hi (x : I → S) (hx : ¬ Function.Injective x) : partTerm x = 0 := by
    have h : ¬ Function.Injective (fun i => (x i : ℚ)) :=
      fun h => hx (fun _ _ heq => h (congrArg Subtype.val heq))
    simp [partTerm, gridTerm, padded, eval_collapsed_noninjective m _ h]
  have hvsum : (∑ x ∈ @Fintype.piFinset (Vertex m) (Classical.decEq _) _ (fun _ => ℚ)
        (fun _ => S), gridTerm S (padded (graph m) b) x) = ∑ x, vertexTerm x := by
    refine (grid_sum_subtype (Classical.decEq _) S _).trans ?_
    apply Finset.sum_congr _ (fun _ _ => rfl)
    exact congrArg (fun inst => @Finset.univ _ inst) (Subsingleton.elim _ _)
  have hisum : (∑ x ∈ @Fintype.piFinset I (Classical.decEq _) _ (fun _ => ℚ)
        (fun _ => S), gridTerm S (padded (collapsed m) (partPadding b)) x) =
        ∑ x, partTerm x := by
    refine (grid_sum_subtype (Classical.decEq _) S _).trans ?_
    apply Finset.sum_congr _ (fun _ _ => rfl)
    exact congrArg (fun inst => @Finset.univ _ inst) (Subsingleton.elim _ _)
  rw [hvsum, hisum]
  rw [sum_supported _ _ hv, sum_supported _ _ hi, Finset.sum_mul]
  let e : {x : I → S // Function.Injective x} ≃ (I ≃ S) :=
    { toFun := fun x => Equiv.ofBijective x.val
          ((Fintype.bijective_iff_injective_and_card _).2 ⟨x.property, hc.symm⟩)
      invFun := fun x => ⟨x, x.injective⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => Equiv.ext fun _ => rfl }
  let q := ProperGridColors.equiv (m := m) hm hc
  calc
    (∑ x, vertexTerm (Subtype.val x)) =
        ∑ y : I ≃ S, vertexTerm (q.symm y).val :=
      (q.symm.sum_comp (fun x => vertexTerm x.val)).symm
    _ = ∑ y : I ≃ S, partTerm (e.symm y).val * collapseSign m := by
      apply Finset.sum_congr rfl
      intro y _
      let x : I → ℚ := fun i => (y i : ℚ)
      have hx : Function.Injective x := fun _ _ h => y.injective (Subtype.ext h)
      have hden (i : I) : GridCoefficient.denominator S (x i) = D x i :=
        palette_denominator S y y.bijective i
      change gridTerm S (padded (graph m) b) (fun v => x v.1) =
        gridTerm S (padded (collapsed m) (partPadding b)) x * collapseSign m
      simp only [gridTerm, padded, map_mul, eval_graph_constant, eval_collapsed,
        eval_padding_constant, Fintype.prod_sigma, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, hden]
      calc
        _ = (P m x / (∏ i, D x i ^ m i)) * eval x (monomial (partPadding b) 1) := by ring
        _ = _ := by rw [grid_weight_cancellation m hm x hx]; ring
    _ = ∑ x : {x : I → S // Function.Injective x}, partTerm x.val * collapseSign m :=
      e.symm.sum_comp (fun x => partTerm x.val * collapseSign m)
  apply Finset.sum_congr _ (fun _ _ => rfl)
  exact congrArg (fun inst => @Finset.univ _ inst) (Subsingleton.elim _ _)

/-- The padded constant coefficients differ by a common nonzero sign whenever
both padded polynomials fit their respective grid degree budgets. -/
private theorem padded_coefficient_eq (m : I → ℕ) (hm : ∀ i, 0 < m i)
    (S : Finset ℚ) (hS : S.card = Fintype.card I) (hpos : S.Nonempty)
    (b : Vertex m →₀ ℕ)
    (hg : (padded (graph m) b).totalDegree ≤ Fintype.card (Vertex m) * (S.card - 1))
    (hc : (padded (collapsed m) (partPadding b)).totalDegree ≤ Fintype.card I * (S.card - 1)) :
    (padded (graph m) b).coeff (GridCoefficient.constantExponent (S.card - 1)) =
      (padded (collapsed m) (partPadding b)).coeff
        (GridCoefficient.constantExponent (S.card - 1)) * collapseSign m := by
  rw [GridCoefficient.coeff_eq_grid_sum S hpos _ hg, GridCoefficient.coeff_eq_grid_sum S hpos _ hc]
  exact padded_grid_sum m hm S hS b

end Grid

private def graphDegree (m : I → ℕ) : ℕ :=
  ∑ p ∈ (upperPairs : Finset (I × I)), m p.1 * m p.2

private def collapsedDegree (m : I → ℕ) : ℕ :=
  ∑ p ∈ (upperPairs : Finset (I × I)), ((m p.1 - 1) * (m p.2 - 1) + 1)

private theorem homogeneous_graph (m : I → ℕ) : (graph m).IsHomogeneous (graphDegree m) := by
  unfold graph graphDegree
  apply IsHomogeneous.prod
  intro p _
  have h : (∏ u : Fin (m p.1), ∏ v : Fin (m p.2),
      (X ⟨p.1, u⟩ - X ⟨p.2, v⟩ : MvPolynomial (Vertex m) ℚ)).IsHomogeneous
      (∑ _u : Fin (m p.1), ∑ _v : Fin (m p.2), (1 : ℕ)) := by
    apply IsHomogeneous.prod
    intro u _
    apply IsHomogeneous.prod
    intro v _
    exact (isHomogeneous_X _ _).sub (isHomogeneous_X _ _)
  simpa using h

private theorem homogeneous_collapsed (m : I → ℕ) :
    (collapsed m).IsHomogeneous (collapsedDegree m) := by
  unfold collapsed collapsedDegree
  apply IsHomogeneous.prod
  intro p _
  simpa only [one_mul] using
    ((isHomogeneous_X ℚ p.1).sub (isHomogeneous_X ℚ p.2)).pow
      ((m p.1 - 1) * (m p.2 - 1) + 1)

private theorem sum_upper_incidence (f : I → ℕ) :
    (∑ p ∈ upperPairs, (f p.1 + f p.2)) =
      ∑ i : I, f i * (Fintype.card I - 1) := by
  let _ : DecidableEq I := LinearOrder.toDecidableEq
  let lower : Finset (I × I) := Finset.univ.filter (fun p => p.2 < p.1)
  let off : Finset (I × I) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hswap : (∑ p ∈ upperPairs, f p.2) = ∑ p ∈ lower, f p.1 := by
    refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simpa [upperPairs, lower] using hp
    · intro p hp
      simpa [upperPairs, lower] using hp
    · intro p _
      exact Prod.swap_swap p
    · intro p _
      exact Prod.swap_swap p
    · intros
      rfl
  have hsplit : upperPairs ∪ lower = off := by
    ext p
    simp [upperPairs, lower, off, lt_or_lt_iff_ne]
  have hdisjoint : Disjoint (upperPairs : Finset (I × I)) lower := by
    refine Finset.disjoint_left.mpr fun p hp hl => ?_
    exact (not_lt_of_gt (Finset.mem_filter.mp hp).2) (Finset.mem_filter.mp hl).2
  rw [Finset.sum_add_distrib, hswap, ← Finset.sum_union hdisjoint, hsplit]
  calc
    (∑ p ∈ off, f p.1) = ∑ i : I, ∑ j ∈ Finset.univ.erase i, f i := by
      have herase (i : I) :
          Finset.univ.erase i = Finset.univ.filter (fun j => i ≠ j) := by
        ext j
        simp [ne_comm]
      simp only [herase, off, Finset.sum_filter, ← Finset.univ_product_univ,
        Finset.sum_product]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Nat.nsmul_eq_mul, Nat.mul_comm]

private theorem degree_balance (m : I → ℕ) (hm : ∀ i, 0 < m i) :
    graphDegree m + Fintype.card I * (Fintype.card I - 1) =
      collapsedDegree m + Fintype.card (Vertex m) * (Fintype.card I - 1) := by
  let d := Fintype.card I - 1
  have hpair (i j : I) :
      m i * m j = ((m i - 1) * (m j - 1) + 1) + ((m i - 1) + (m j - 1)) := by
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hm i))
    obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hm j))
    rw [ha, hb]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    ring
  have hg : graphDegree m = collapsedDegree m + ∑ i : I, (m i - 1) * d := by
    unfold graphDegree collapsedDegree
    simp only [hpair, Finset.sum_add_distrib]
    rw [← Finset.sum_add_distrib (f := fun p : I × I => m p.1 - 1),
      sum_upper_incidence (fun i => m i - 1)]
  have hc : (∑ i : I, m i * d) = Fintype.card (Vertex m) * d := by
    rw [← Finset.sum_mul, Fintype.card_sigma]
    simp
  have hb : (∑ i : I, (m i - 1) * d) + Fintype.card I * d = ∑ i : I, m i * d := by
    rw [← show (∑ _ : I, d) = Fintype.card I * d by simp, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Nat.add_one_mul, Nat.sub_add_cancel (hm i)]
  change graphDegree m + Fintype.card I * d =
    collapsedDegree m + Fintype.card (Vertex m) * d
  rw [hg, Nat.add_assoc, hb, hc]

omit [LinearOrder I] in
private theorem degree_partPadding {m : I → ℕ} (b : Vertex m →₀ ℕ) :
    (partPadding b).degree = b.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_sigma]
  rfl

private theorem totalDegree_padded_le {V : Type*} {Q : MvPolynomial V ℚ}
    {n : ℕ} (h : Q.IsHomogeneous n) (b : V →₀ ℕ) :
    (padded Q b).totalDegree ≤ n + b.degree := by
  exact (h.mul (isHomogeneous_monomial 1 rfl)).totalDegree_le

private theorem budget_equiv (m : I → ℕ) (hm : ∀ i, 0 < m i) (b : Vertex m →₀ ℕ) :
    graphDegree m + b.degree ≤ Fintype.card (Vertex m) * (Fintype.card I - 1) ↔
      collapsedDegree m + (partPadding b).degree ≤ Fintype.card I * (Fintype.card I - 1) := by
  rw [degree_partPadding]
  have h := degree_balance m hm
  omega

private theorem bounded_padded_coefficient_eq (m : I → ℕ) (hm : ∀ i, 0 < m i)
    (S : Finset ℚ) (hS : S.card = Fintype.card I) (hpos : S.Nonempty)
    (b : Vertex m →₀ ℕ)
    (hb : graphDegree m + b.degree ≤ Fintype.card (Vertex m) * (Fintype.card I - 1)) :
    (padded (graph m) b).coeff (GridCoefficient.constantExponent (Fintype.card I - 1)) =
      (padded (collapsed m) (partPadding b)).coeff
        (GridCoefficient.constantExponent (Fintype.card I - 1)) * collapseSign m := by
  have hg := (totalDegree_padded_le (homogeneous_graph m) b).trans hb
  have hc := (totalDegree_padded_le (homogeneous_collapsed m) (partPadding b)).trans
    ((budget_equiv m hm b).mp hb)
  rw [← hS]
  exact padded_coefficient_eq m hm S hS hpos b (by rwa [hS]) (by rwa [hS])

private theorem add_degree_complement {V : Type*} [Fintype V] (d : ℕ) (a : V →₀ ℕ)
    (ha : a ≤ GridCoefficient.constantExponent d) :
    a.degree + (GridCoefficient.constantExponent d - a).degree = Fintype.card V * d := by
  rw [← map_add, add_comm a, tsub_add_cancel_of_le ha, Finsupp.degree_eq_sum]
  change (∑ _ : V, d) = _
  simp

private theorem coeff_padded {V : Type*} [Fintype V] (Q : MvPolynomial V ℚ)
    (b : V →₀ ℕ) (d : ℕ) :
    (padded Q b).coeff (GridCoefficient.constantExponent d) =
      if b ≤ GridCoefficient.constantExponent d then
        Q.coeff (GridCoefficient.constantExponent d - b) else 0 := by
  simp [padded, coeff_mul_monomial']

private theorem coeff_pad_complement {V : Type*} [Fintype V] (Q : MvPolynomial V ℚ)
    (a : V →₀ ℕ) (d : ℕ) (ha : a ≤ GridCoefficient.constantExponent d) :
    (padded Q (GridCoefficient.constantExponent d - a)).coeff
      (GridCoefficient.constantExponent d) = Q.coeff a := by
  rw [coeff_padded, ite_eq_left tsub_le_self, tsub_tsub_cancel_of_le ha]

private noncomputable def representativePadding {m : I → ℕ} (b : I →₀ ℕ) : Vertex m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => if v.2.val = 0 then b v.1 else 0

omit [LinearOrder I] in
private theorem partPadding_representative {m : I → ℕ} (hm : ∀ i, 0 < m i)
    (b : I →₀ ℕ) : partPadding (representativePadding (m := m) b) = b := by
  apply Finsupp.ext
  intro i
  change (∑ u : Fin (m i), if u.val = 0 then b i else 0) = b i
  let rep : Fin (m i) := ⟨0, hm i⟩
  rw [Finset.sum_eq_single rep]
  · simp [rep]
  · intro u _ hne
    exact ite_eq_right (fun h => hne (Fin.ext h))
  · simp

/-- A chromatic-cap coefficient exists for the complete multipartite graph
if and only if it exists for the collapsed polynomial. -/
theorem exists_coeff_at_cap_iff (m : I → ℕ) (hm : ∀ i, 0 < m i) :
    (∃ a : Vertex m →₀ ℕ, (∀ v, a v ≤ Fintype.card I - 1) ∧ (graph m).coeff a ≠ 0) ↔
      (∃ a : I →₀ ℕ, (∀ i, a i ≤ Fintype.card I - 1) ∧ (collapsed m).coeff a ≠ 0) := by
  classical
  rcases isEmpty_or_nonempty I with hI | hI
  · have hp : (upperPairs : Finset (I × I)) = ∅ := by
      ext p
      exact isEmptyElim p.1
    have hg : graph m = 1 := by simp [graph, hp]
    have hc : collapsed m = 1 := by simp [collapsed, hp]
    exact iff_of_true ⟨0, fun _ => Nat.zero_le _, by simp [hg]⟩
      ⟨0, fun _ => Nat.zero_le _, by simp [hc]⟩
  let n := Fintype.card I
  let d := n - 1
  let S : Finset ℚ := (Finset.range n).map ⟨fun j : ℕ => (j : ℚ), by
    intro i j hij
    change (i : ℚ) = (j : ℚ) at hij
    exact_mod_cast hij⟩
  have hS : S.card = n := by simp [S]
  have hpos : S.Nonempty := Finset.card_pos.mp (hS.symm ▸ Fintype.card_pos)
  constructor
  · rintro ⟨a, ha, hcoeff⟩
    let b := GridCoefficient.constantExponent d - a
    have ha' : a ≤ GridCoefficient.constantExponent d := ha
    have hx := add_degree_complement d a ha'
    have hd : a.degree = graphDegree m := by
      simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using (homogeneous_graph m) hcoeff
    have hb : graphDegree m + b.degree ≤ Fintype.card (Vertex m) * d := by
      exact le_of_eq (hd ▸ hx)
    have htransfer := bounded_padded_coefficient_eq m hm S hS hpos b hb
    change (padded (graph m) (GridCoefficient.constantExponent d - a)).coeff
      (GridCoefficient.constantExponent d) = _ at htransfer
    rw [coeff_pad_complement _ _ _ ha', coeff_padded] at htransfer
    by_cases hcap : partPadding b ≤ GridCoefficient.constantExponent d
    · rw [ite_eq_left hcap] at htransfer
      refine ⟨GridCoefficient.constantExponent d - partPadding b, ?_, ?_⟩
      · intro i
        exact Nat.sub_le d (partPadding b i)
      · intro hz
        change (collapsed m).coeff
          (GridCoefficient.constantExponent (Fintype.card I - 1) - partPadding b) = 0 at hz
        rw [hz, zero_mul] at htransfer
        exact hcoeff htransfer
    · rw [ite_eq_right hcap, zero_mul] at htransfer
      exact (hcoeff htransfer).elim
  · rintro ⟨a, ha, hcoeff⟩
    let c := GridCoefficient.constantExponent d - a
    let b := representativePadding (m := m) c
    have ha' : a ≤ GridCoefficient.constantExponent d := ha
    have hpart : partPadding b = c := partPadding_representative hm c
    have hbcap : b ≤ GridCoefficient.constantExponent d := by
      intro v
      change (if v.2.val = 0 then d - a v.1 else 0) ≤ d
      split <;> omega
    have hx := add_degree_complement d a ha'
    have hd : a.degree = collapsedDegree m := by
      simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using (homogeneous_collapsed m) hcoeff
    have hc : collapsedDegree m + (partPadding b).degree ≤ n * d := by
      rw [hpart]
      exact le_of_eq (hd ▸ hx)
    have hb := (budget_equiv m hm b).mpr hc
    have htransfer := bounded_padded_coefficient_eq m hm S hS hpos b hb
    rw [coeff_padded, ite_eq_left hbcap, hpart] at htransfer
    change _ = (padded (collapsed m) (GridCoefficient.constantExponent d - a)).coeff
      (GridCoefficient.constantExponent d) * collapseSign m at htransfer
    rw [coeff_pad_complement _ _ _ ha'] at htransfer
    refine ⟨GridCoefficient.constantExponent d - b, fun v => Nat.sub_le d (b v), ?_⟩
    rw [htransfer]
    exact mul_ne_zero hcoeff (collapseSign_ne_zero m)

end CollapseTransfer

end D5.S3.Combinatorics.Graph.Coloring.SikoraCollapseTransfer
