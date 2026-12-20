/- GID: D5/S3/Combinatorics/Graph/Coloring/KnorCoefficient
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/KnorCoefficient
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   utility: none
   digest: Finite-grid and modular coefficients certify graph list colorings. -/

import D5.S3.Combinatorics.Graph.Coloring.SikoraGraphPolynomial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.ZMod.Basic

/-!
# Graph polynomial coefficients from finite grids

A coordinate grid has one more point than the requested exponent in that
coordinate. An evaluation at a nonproper assignment contributes zero, so the
sum may be restricted to proper assignments in the grid. The coefficient can
be computed in a prime field and then used through the rational
Combinatorial Nullstellensatz.
-/

namespace D5.S3.Combinatorics.Graph.Coloring.Knor

open Finset MvPolynomial
open SikoraGraphPolynomial (graphPolynomial)
open scoped BigOperators

section GridCoefficient

variable {V K : Type*} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]

/-- The interpolation gridDenominator at a node of a finite grid. -/
def gridDenominator (S : Finset K) (x : K) : K :=
  ∏ y ∈ S.erase x, (x - y)

private theorem sum_pow_div_denominator (S : Finset K) (k : ℕ) (hk : k < S.card) :
    (∑ x ∈ S, x ^ k / gridDenominator S x) = if S.card - 1 = k then 1 else 0 := by
  have hdegree : (Polynomial.X ^ k : Polynomial K).degree < S.card := by
    rw [Polynomial.degree_X_pow]
    exact_mod_cast hk
  have hinj : Set.InjOn (id : K → K) (↑S : Set K) := fun _ _ _ _ h => h
  simpa only [gridDenominator, id, Polynomial.eval_X_pow, Polynomial.coeff_X_pow] using
    (Lagrange.coeff_eq_sum hinj hdegree).symm

omit [DecidableEq V] in
private theorem eq_of_degree_le_of_le {a b : V →₀ ℕ}
    (hcap : a.degree ≤ b.degree) (hle : ∀ i, b i ≤ a i) : a = b := by
  classical
  have hcap' : (∑ i : V, a i) ≤ ∑ i : V, b i := by
    have hdegree (t : V →₀ ℕ) : t.degree = ∑ i : V, t i := by
      change t.sum (fun (_ : V) (k : ℕ) => k) = _
      exact Finsupp.sum_fintype t (fun (_ : V) (k : ℕ) => k) (fun _ => rfl)
    rw [← hdegree a, ← hdegree b]
    exact hcap
  ext i
  apply le_antisymm _ (hle i)
  by_contra! hlt
  exact (not_lt_of_ge hcap') (Finset.sum_lt_sum (fun j _ => hle j) ⟨i, mem_univ i, hlt⟩)

private theorem coeff_monomial_eq_grid_sum (S : V → Finset K)
    (a b : V →₀ ℕ) (c : K) (hS : ∀ i, (S i).card = b i + 1)
    (hcap : a.degree ≤ b.degree) :
    (monomial a c).coeff b =
      ∑ x ∈ Fintype.piFinset S, eval x (monomial a c) / (∏ i : V, gridDenominator (S i) (x i)) := by
  classical
  have hfactor :
      (∑ x ∈ Fintype.piFinset S, eval x (monomial a c) / (∏ i : V, gridDenominator (S i) (x i))) =
        c * ∏ i : V, ∑ t ∈ S i, t ^ a i / gridDenominator (S i) t := by
    rw [Finset.prod_univ_sum S (fun i t => t ^ a i / gridDenominator (S i) t), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib, mul_assoc]
  rw [hfactor, MvPolynomial.coeff_monomial]
  by_cases h : ∃ i, a i < b i
  · obtain ⟨i, hi⟩ := h
    have hne : a ≠ b := fun he => hi.ne (congrArg (fun p : V →₀ ℕ => p i) he)
    have hzero : (∑ t ∈ S i, t ^ a i / gridDenominator (S i) t) = 0 := by
      rw [sum_pow_div_denominator (S i) (a i) (by rw [hS]; omega), hS, Nat.add_sub_cancel]
      simp [hi.ne.symm]
    rw [ite_eq_right hne, Finset.prod_eq_zero (Finset.mem_univ i) hzero, mul_zero]
  · have heq : a = b := eq_of_degree_le_of_le hcap (fun i => Nat.le_of_not_gt (fun hi => h ⟨i, hi⟩))
    subst a
    rw [ite_eq_left rfl]
    have hone (i : V) : (∑ t ∈ S i, t ^ b i / gridDenominator (S i) t) = 1 := by
      rw [sum_pow_div_denominator (S i) (b i) (by rw [hS]; omega), hS, Nat.add_sub_cancel]
      simp
    simp only [hone, Finset.prod_const_one, mul_one]

private theorem coeff_eq_grid_sum (S : V → Finset K) (P : MvPolynomial V K)
    (b : V →₀ ℕ) (hS : ∀ i, (S i).card = b i + 1)
    (hcap : P.totalDegree ≤ b.degree) :
    P.coeff b = ∑ x ∈ Fintype.piFinset S, eval x P / (∏ i : V, gridDenominator (S i) (x i)) := by
  classical
  conv_lhs => rw [P.as_sum, MvPolynomial.coeff_sum]
  calc
    _ = ∑ a ∈ P.support, ∑ x ∈ Fintype.piFinset S,
          eval x (monomial a (P.coeff a)) / (∏ i : V, gridDenominator (S i) (x i)) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact coeff_monomial_eq_grid_sum S a b _ hS ((le_totalDegree ha).trans hcap)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← map_sum, ← P.as_sum]

end GridCoefficient

section GraphPolynomial

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The edge factors of the graph polynomial, oriented by vertex order. -/
def orientedEdges (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (V × V) :=
  univ.filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2

private theorem graphPolynomial_eq_prod (R : Type*) [CommRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphPolynomial R G = ∏ p ∈ orientedEdges G, (X p.1 - X p.2) := by
  unfold graphPolynomial
  congr 1
  ext p
  simp [orientedEdges, SikoraGraphPolynomial.upperEdges]

private theorem graphPolynomial_homogeneous' (R : Type*) [CommRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (graphPolynomial R G).IsHomogeneous (orientedEdges G).card := by
  rw [graphPolynomial_eq_prod]
  simpa using IsHomogeneous.prod (orientedEdges G)
    (fun p => (X p.1 - X p.2 : MvPolynomial V R)) (fun _ => 1)
    (fun _ _ => (isHomogeneous_X R _).sub (isHomogeneous_X R _))

private theorem eval_eq_edgeProduct {R : Type*} [CommRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → R) :
    eval x (graphPolynomial R G) = ∏ p ∈ orientedEdges G, (x p.1 - x p.2) := by
  rw [graphPolynomial_eq_prod]
  simp [map_prod]

private theorem eval_eq_zero_of_conflict {R : Type*} [CommRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → R)
    {u v : V} (h : G.Adj u v) (he : x u = x v) : eval x (graphPolynomial R G) = 0 := by
  rw [eval_eq_edgeProduct]
  rcases lt_or_gt_of_ne h.ne with huv | hvu
  · exact Finset.prod_eq_zero (i := (u, v)) (by simp [orientedEdges, huv, h]) (sub_eq_zero.mpr he)
  · exact Finset.prod_eq_zero (i := (v, u)) (by simp [orientedEdges, hvu, h.symm]) (sub_eq_zero.mpr he.symm)

/-- The graph polynomial coefficient is a weighted sum over proper assignments
in coordinate grids of sizes one more than the target exponents. -/
theorem graphCoefficient_eq_sum {K : Type*} [Field K] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : V → Finset K) (b : V →₀ ℕ)
    (hS : ∀ i, (S i).card = b i + 1) (hdeg : (orientedEdges G).card ≤ b.degree) :
    (graphPolynomial K G).coeff b =
      ∑ x ∈ (Fintype.piFinset S).filter (fun x => ∀ u v, G.Adj u v → x u ≠ x v),
        (∏ p ∈ orientedEdges G, (x p.1 - x p.2)) / (∏ i, gridDenominator (S i) (x i)) := by
  classical
  rw [coeff_eq_grid_sum S _ _ hS ((graphPolynomial_homogeneous' K G).totalDegree_le.trans hdeg),
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs with hx
  · rw [eval_eq_edgeProduct]
  · push Not at hx
    obtain ⟨u, v, h, he⟩ := hx
    rw [eval_eq_zero_of_conflict G x h he, zero_div]

private theorem map_graphPolynomial' {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (G : SimpleGraph V) [DecidableRel G.Adj] :
    map f (graphPolynomial R G) = graphPolynomial S G := by
  simp only [graphPolynomial_eq_prod, map_prod, map_sub, map_X]

/-- A nonzero residue of the graph polynomial coefficient implies a proper list
coloring for every palette of rational labels exceeding the coordinate exponents. -/
theorem listColoring_of_zmod_coefficient (p : ℕ) [NeZero p]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V →₀ ℕ) (hcoeff : (graphPolynomial (ZMod p) G).coeff b ≠ 0)
    (L : V → Finset ℚ) (hL : ∀ v, b v < (L v).card) :
    ∃ x : V → ℚ, (∀ v, x v ∈ L v) ∧ ∀ u v, G.Adj u v → x u ≠ x v := by
  have hz : (graphPolynomial ℤ G).coeff b ≠ 0 := by
    intro h
    apply hcoeff
    rw [← map_graphPolynomial' (Int.castRingHom (ZMod p)), coeff_map, h, map_zero]
  have hq : (graphPolynomial ℚ G).coeff b ≠ 0 := by
    rw [← map_graphPolynomial' (Int.castRingHom ℚ), coeff_map]
    change ((graphPolynomial ℤ G).coeff b : ℚ) ≠ 0
    exact_mod_cast hz
  have hP : graphPolynomial ℚ G ≠ 0 := by
    intro h
    exact hq (by simp [h])
  have hhom := graphPolynomial_homogeneous' ℚ G
  have hdegree : (graphPolynomial ℚ G).totalDegree = b.degree := by
    rw [hhom.totalDegree hP, hhom.degree_eq_sum_deg_support (mem_support_iff.mpr hq)]
    rfl
  obtain ⟨x, hxS, hx⟩ := combinatorial_nullstellensatz_exists_eval_nonzero
    (graphPolynomial ℚ G) b hq hdegree L hL
  exact ⟨x, hxS, fun u v h he => hx (eval_eq_zero_of_conflict G x h he)⟩

end GraphPolynomial


section GridSearch

variable {K : Type*} [DecidableEq K]

private def extendAssignment {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj]
    (S : Finset K) (x : Fin n → K) : Finset (Fin (n + 1) → K) :=
  (S.filter fun a => ∀ j : Fin n, G.Adj 0 j.succ → a ≠ x j).map
    ⟨fun a => Fin.cons a x, fun _ _ h => by simpa using congrFun h 0⟩

private theorem extendAssignment_disjoint {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    [DecidableRel G.Adj] (S : Finset K) (s : Finset (Fin n → K)) :
    (s : Set (Fin n → K)).PairwiseDisjoint (extendAssignment G S) := by
  intro x _ y _ hne
  apply Finset.disjoint_left.mpr
  intro a ha hb
  unfold extendAssignment at ha hb
  obtain ⟨u, _, hu⟩ := Finset.mem_map.mp ha
  obtain ⟨v, _, hv⟩ := Finset.mem_map.mp hb
  change Fin.cons u x = a at hu
  change Fin.cons v y = a at hv
  exact hne (by simpa only [Fin.tail_cons] using congrArg (fun z : Fin (n + 1) → K => Fin.tail z) (hu.trans hv.symm))

/-- Enumerate proper grid assignments by adjoining each vertex to an already
proper assignment of the remaining vertices. -/
def properGrid : (n : ℕ) → (G : SimpleGraph (Fin n)) → [DecidableRel G.Adj] →
    (Fin n → Finset K) → Finset (Fin n → K)
  | 0, _, _, _ => {Fin.elim0}
  | n + 1, G, _, S =>
    let s := properGrid n (G.comap Fin.succ) (fun i => S i.succ)
    s.disjiUnion (extendAssignment G (S 0)) (extendAssignment_disjoint G (S 0) s)

private theorem mem_properGrid {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Fin n → Finset K) (x : Fin n → K) :
    x ∈ properGrid n G S ↔ (∀ i, x i ∈ S i) ∧ ∀ i j, G.Adj i j → x i ≠ x j := by
  induction n with
  | zero =>
    have hx : x = Fin.elim0 := Subsingleton.elim _ _
    simp [properGrid, hx]
  | succ n ih =>
    simp only [properGrid, Finset.mem_disjiUnion, extendAssignment, Finset.mem_map,
      Finset.mem_filter, ih]
    constructor
    · rintro ⟨t, ⟨hm, hp⟩, a, ⟨ha, hc⟩, h⟩
      change Fin.cons a t = x at h
      subst x
      refine ⟨?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using ha
        · simpa using hm j
      · intro i j
        refine Fin.cases ?_ (fun u => ?_) i
        · refine Fin.cases ?_ (fun v => ?_) j
          · exact fun h => False.elim (h.ne rfl)
          · simpa using hc v
        · refine Fin.cases ?_ (fun v => ?_) j
          · intro h
            simpa using (hc u h.symm).symm
          · simpa using hp u v
    · rintro ⟨hm, hp⟩
      exact ⟨Fin.tail x, ⟨fun i => hm i.succ, fun i j => hp i.succ j.succ⟩,
        x 0, ⟨hm 0, fun j => hp 0 j.succ⟩, Fin.cons_self_tail x⟩

/-- The coefficient verifier sums products of edge differences divided by the
interpolation denominators over the generated proper grid assignments. -/
def verifyCoefficient {n : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Fin n → Finset K) : K :=
  ∑ x ∈ properGrid n G S,
    (∏ p ∈ orientedEdges G, (x p.1 - x p.2)) / (∏ i, gridDenominator (S i) (x i))

/-- Correctness of the executable coefficient verifier. -/
theorem verifyCoefficient_eq_coeff {n : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Fin n → Finset K) (b : Fin n →₀ ℕ)
    (hS : ∀ i, (S i).card = b i + 1) (hdeg : (orientedEdges G).card ≤ b.degree) :
    verifyCoefficient G S = (graphPolynomial K G).coeff b := by
  rw [graphCoefficient_eq_sum G S b hS hdeg]
  unfold verifyCoefficient
  congr 1
  ext x
  simp only [mem_properGrid, Finset.mem_filter, Fintype.mem_piFinset]

end GridSearch

end D5.S3.Combinatorics.Graph.Coloring.Knor
