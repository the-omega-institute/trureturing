/- GID: D5/S3/Combinatorics/Graph/PowerGraphs/SilveiraContrerasCompletePowerGraph
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/PowerGraphs/SilveiraContrerasCompletePowerGraph
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The full generalized power graph of a finite group is complete exactly when its normal subgroups form a chain. -/

import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.GroupTheory.OrderOfElement

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.PowerGraphs.SilveiraContrerasCompletePowerGraph

variable {G : Type*} [Group G]

/-- The target is an ordered nonempty product of conjugates of the source. -/
private def ConjugateProduct (x y : G) : Prop :=
  ∃ xs : List G, xs ≠ [] ∧ (∀ z ∈ xs, ∃ g : G, g⁻¹ * x * g = z) ∧ xs.prod = y

/-- The full undirected generalized power graph of arXiv:2611.17525v1, Section 1. -/
def fullPowerGraph (G : Type*) [Group G] : SimpleGraph G where
  Adj x y := x ≠ y ∧ (ConjugateProduct x y ∨ ConjugateProduct y x)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem mem_singleton_normalClosure_iff_product [Finite G] (x y : G) :
    y ∈ Subgroup.normalClosure ({x} : Set G) ↔ ConjugateProduct x y := by
  have conjugate_iff (z : G) :
      z ∈ Group.conjugatesOfSet ({x} : Set G) ↔ ∃ g : G, g⁻¹ * x * g = z := by
    constructor
    · intro hz
      obtain ⟨a, ha, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hz
      obtain rfl : a = x := Set.mem_singleton_iff.mp ha
      obtain ⟨g, hg⟩ := isConj_iff.mp hc
      exact ⟨g⁻¹, by simpa only [inv_inv] using hg⟩
    · rintro ⟨g, rfl⟩
      exact Group.mem_conjugatesOfSet_iff.mpr
        ⟨x, Set.mem_singleton x, isConj_iff.mpr ⟨g⁻¹, by simp only [inv_inv]⟩⟩
  change y ∈ (Subgroup.closure (Group.conjugatesOfSet ({x} : Set G))).toSubmonoid ↔ _
  rw [Subgroup.closure_toSubmonoid_of_finite]
  constructor
  · intro hy
    obtain ⟨xs, hxs, hprod⟩ := Submonoid.exists_list_of_mem_closure hy
    cases xs with
    | nil =>
      change 1 = y at hprod
      subst y
      refine ⟨List.replicate (orderOf x) x, ?_, ?_, ?_⟩
      · simpa using (orderOf_pos x).ne'
      · intro z hz
        obtain rfl : z = x := List.eq_of_mem_replicate hz
        exact ⟨1, by simp⟩
      · rw [List.prod_replicate, pow_orderOf_eq_one]
    | cons z zs =>
      exact ⟨z :: zs, List.cons_ne_nil _ _, fun a ha => (conjugate_iff a).mp (hxs a ha), hprod⟩
  · rintro ⟨xs, _, hxs, rfl⟩
    exact Submonoid.list_prod_mem _ fun z hz =>
      Submonoid.subset_closure ((conjugate_iff z).mpr (hxs z hz))

private theorem not_adj_of_separated [Finite G] {N M : Subgroup G} [N.Normal] [M.Normal]
    {x y : G} (hxN : x ∈ N) (hxM : x ∉ M) (hyM : y ∈ M) (hyN : y ∉ N) :
    ¬ (fullPowerGraph G).Adj x y := by
  rintro ⟨_, hxy | hyx⟩
  · exact hyN (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hxN)
      ((mem_singleton_normalClosure_iff_product x y).mpr hxy))
  · exact hxM (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hyM)
      ((mem_singleton_normalClosure_iff_product y x).mpr hyx))

/-- Silveira and Contreras Rojas, Problem 3.14, arXiv:2611.17525v1. -/
theorem result (G : Type*) [Group G] [Finite G] :
    fullPowerGraph G = ⊤ ↔
      ∀ (N M : Subgroup G), N.Normal → M.Normal → N ≤ M ∨ M ≤ N := by
  constructor
  · intro h N M hN hM
    let : N.Normal := hN
    let : M.Normal := hM
    by_contra! hnot
    obtain ⟨x, hxN, hxM⟩ := Set.not_subset.mp hnot.1
    obtain ⟨y, hyM, hyN⟩ := Set.not_subset.mp hnot.2
    have hxy : x ≠ y := fun heq => hyN (heq ▸ hxN)
    apply not_adj_of_separated hxN hxM hyM hyN
    rw [h, SimpleGraph.top_adj]
    exact hxy
  · intro h
    apply top_unique
    intro x y hxy
    have hx : x ∈ Subgroup.normalClosure ({x} : Set G) :=
      Subgroup.subset_normalClosure (Set.mem_singleton x)
    have hy : y ∈ Subgroup.normalClosure ({y} : Set G) :=
      Subgroup.subset_normalClosure (Set.mem_singleton y)
    refine ⟨(SimpleGraph.top_adj x y).mp hxy, ?_⟩
    rcases h (Subgroup.normalClosure {x}) (Subgroup.normalClosure {y})
        inferInstance inferInstance with hle | hle
    · exact Or.inr ((mem_singleton_normalClosure_iff_product y x).mp (hle hx))
    · exact Or.inl ((mem_singleton_normalClosure_iff_product x y).mp (hle hy))

end D5.S3.Combinatorics.Graph.PowerGraphs.SilveiraContrerasCompletePowerGraph
