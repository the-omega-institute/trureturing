/- GID: D5/S3/Topology/Separation/FeldmanWilceRemarkTwo
   generality: I
   mirror-B: D5/B/S3/Topology/Separation/FeldmanWilceRemarkTwo
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Topology.Order.UpperLowerSetTopology]
   utility: none
   digest: The lower-set topology on the naturals refutes the necessity of omega-limit-point compactness for finite cliques. -/

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Topology.Order.UpperLowerSetTopology
import Mathlib.Topology.Separation.Basic

/-!
# Feldman–Wilce, Remark 2, first question

In arXiv:2608.13320v1, §1, p. 5, the first question in Remark 2 asks whether
the finite clique property implies ω-limit-point compactness for general spaces.
The lower set topology on the naturals gives a T₀ counterexample. Closedness
of a relation means closedness in the entire product, as in §1, pp. 2–3.
The question is also stated as `OmegaLimitPointCompactNecessaryQuestion` in
the authors' Lean companion.
-/

set_option autoImplicit false

namespace D5.S3.Topology.Separation.FeldmanWilceRemarkTwo

open Set
open Topology.WithLowerSet
open scoped _root_.Topology

universe u

/-- Every clique of a closed orthogonality relation is finite. -/
def FiniteCliqueProperty (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ R : X → X → Prop, Std.Symm R → (∀ x, ¬ R x x) →
    IsClosed {p : X × X | R p.1 p.2} → ∀ A : Set X, A.Pairwise R → A.Finite

/-- Every neighborhood of the point meets the set in infinitely many points. -/
def IsOmegaLimitPoint {X : Type u} [TopologicalSpace X] (x : X) (A : Set X) : Prop :=
  ∀ U ∈ 𝓝 x, (U ∩ A).Infinite

def OmegaLimitPointCompact (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, A.Infinite → ∃ x : X, IsOmegaLimitPoint x A

/-- The implication asked about in the first question of Remark 2. -/
def OmegaLimitPointCompactNecessaryQuestion : Prop :=
  ∀ (X : Type u) (_ : TopologicalSpace X), FiniteCliqueProperty X → OmegaLimitPointCompact X

/-- The naturals with Mathlib's lower set topology. -/
private abbrev LowerNat := Topology.WithLowerSet ℕ

private theorem isOpen_iff_lower_set (U : Set LowerNat) : IsOpen U ↔ IsLowerSet U :=
  Topology.IsLowerSet.isOpen_iff_isLowerSet

private theorem initial_segment_open (n : LowerNat) : IsOpen (Iic n) :=
  (isOpen_iff_lower_set (Iic n)).2 (isLowerSet_Iic n)

private theorem initial_segment_finite (n : LowerNat) : (Iic n).Finite := by
  change (ofLowerSet ⁻¹' {i : ℕ | i ≤ ofLowerSet n}).Finite
  exact (Set.finite_le_nat (ofLowerSet n)).preimage ofLowerSet.injective.injOn

private instance lowerNatT0Space : T0Space LowerNat := by
  apply (t0Space_iff_inseparable LowerNat).2
  intro i j hij
  have hle : i ≤ j := Topology.IsLowerSet.specializes_iff_le.mp hij.specializes
  have hge : j ≤ i := Topology.IsLowerSet.specializes_iff_le.mp hij.specializes'
  apply ofLowerSet.injective
  exact le_antisymm (ofLowerSet_le_iff.mpr hle) (ofLowerSet_le_iff.mpr hge)

private theorem lower_nat_not_t1 : ¬ T1Space LowerNat := by
  intro hT1
  have h : Specializes (toLowerSet (0 : ℕ)) (toLowerSet 1) :=
    Topology.IsLowerSet.specializes_iff_le.mpr (ofLowerSet_le_iff.mp (Nat.zero_le 1))
  exact Nat.zero_ne_one (toLowerSet.injective (t1Space_iff_specializes_imp_eq.mp hT1 h))

/-- Each pair specializes to the diagonal at its maximum. -/
private theorem max_pair_mem_closure_singleton (i j : LowerNat) :
    let k : LowerNat := toLowerSet (max (ofLowerSet i) (ofLowerSet j))
    (k, k) ∈ closure ({(i, j)} : Set (LowerNat × LowerNat)) := by
  let k : LowerNat := toLowerSet (max (ofLowerSet i) (ofLowerSet j))
  change (k, k) ∈ closure ({(i, j)} : Set (LowerNat × LowerNat))
  have hi : Specializes i k :=
    Topology.IsLowerSet.specializes_iff_le.mpr
      (ofLowerSet_le_iff.mp (le_max_left (ofLowerSet i) (ofLowerSet j)))
  have hj : Specializes j k :=
    Topology.IsLowerSet.specializes_iff_le.mpr
      (ofLowerSet_le_iff.mp (le_max_right (ofLowerSet i) (ofLowerSet j)))
  exact (hi.prod hj).mem_closure

/-- A pair in a closed relation forces a loop at the maximum of its coordinates. -/
private theorem closed_irreflexive_eq_empty (R : LowerNat → LowerNat → Prop)
    (hClosed : IsClosed {p : LowerNat × LowerNat | R p.1 p.2})
    (hIrrefl : ∀ i, ¬ R i i) :
    {p : LowerNat × LowerNat | R p.1 p.2} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro ⟨i, j⟩ hij
  let k : LowerNat := toLowerSet (max (ofLowerSet i) (ofLowerSet j))
  have hsub : ({(i, j)} : Set (LowerNat × LowerNat)) ⊆
      {p : LowerNat × LowerNat | R p.1 p.2} :=
    Set.singleton_subset_iff.mpr hij
  have hdiag : (k, k) ∈ {p : LowerNat × LowerNat | R p.1 p.2} :=
    closure_minimal hsub hClosed (max_pair_mem_closure_singleton i j)
  exact hIrrefl k hdiag

private theorem lower_nat_finite_clique_property : FiniteCliqueProperty LowerNat := by
  intro R _ hIrrefl hClosed A hClique
  by_contra hFinite
  obtain ⟨i, hi, j, hj, hij⟩ := Set.Infinite.nontrivial hFinite
  exact (Set.eq_empty_iff_forall_notMem.mp
    (closed_irreflexive_eq_empty R hClosed hIrrefl)) (i, j) (hClique hi hj hij)

private theorem no_omega_limit_point (n : LowerNat) (A : Set LowerNat) :
    ¬ IsOmegaLimitPoint n A := by
  intro hn
  have hNeighborhood : Iic n ∈ 𝓝 n :=
    (initial_segment_open n).mem_nhds (Set.mem_Iic.mpr le_rfl)
  exact hn (Iic n) hNeighborhood
    ((initial_segment_finite n).subset inter_subset_left)

private theorem lower_nat_infinite : (univ : Set LowerNat).Infinite := by
  exact Set.infinite_univ_iff.mpr
    (Infinite.of_injective (toLowerSet : ℕ ≃ LowerNat) toLowerSet.injective)

/-- A T₀, non-T₁ space with finite cliques that fails ω-limit-point compactness. -/
private theorem remark_two_first_counterexample :
    T0Space LowerNat ∧ ¬ T1Space LowerNat ∧
      FiniteCliqueProperty LowerNat ∧ ¬ OmegaLimitPointCompact LowerNat := by
  refine ⟨inferInstance, lower_nat_not_t1, lower_nat_finite_clique_property, ?_⟩
  intro hCompact
  obtain ⟨n, hn⟩ := hCompact univ lower_nat_infinite
  exact no_omega_limit_point n univ hn

/-- The first question of Remark 2 has a negative answer already in `Type`. -/
theorem not_finiteCliqueProperty_imp_omegaLimitPointCompact :
    ¬ (∀ (X : Type) (t : TopologicalSpace X),
      @FiniteCliqueProperty X t → @OmegaLimitPointCompact X t) := by
  intro h
  obtain ⟨_, _, hFinite, hNotCompact⟩ := remark_two_first_counterexample
  exact hNotCompact (h LowerNat inferInstance hFinite)

end D5.S3.Topology.Separation.FeldmanWilceRemarkTwo
