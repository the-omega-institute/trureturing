/- GID: D5/S3/Topology/StableCategory/CentroidOmission
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/CentroidOmission
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A distinct-omission bound chooses two vertices hitting all branches at a centroid. -/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.CentroidOmission

/-- With fewer than twice as many branch omissions as centre vertices,
some centre vertex is omitted in at most one branch. The omitted set of a
branch records distinct vertices, regardless of occurrence multiplicity. -/
private theorem exists_mem_card_omitting_branches_le_one
    {V I : Type*} [DecidableEq V] (centre : Finset V) (branches : Finset I)
    (omitted : I → Finset V) (inside : ∀ j ∈ branches, omitted j ⊆ centre)
    (budget : (∑ j ∈ branches, (omitted j).card) < 2 * centre.card) :
    ∃ a ∈ centre, (branches.filter fun j => a ∈ omitted j).card ≤ 1 := by
  classical
  have count :
      (∑ a ∈ centre, (branches.filter fun j => a ∈ omitted j).card) =
        ∑ j ∈ branches, (omitted j).card := by
    calc
      _ = ∑ a ∈ centre, ∑ j ∈ branches, if a ∈ omitted j then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        exact_mod_cast Finset.natCast_card_filter (R := ℕ) (fun j => a ∈ omitted j) branches
      _ = ∑ j ∈ branches, ∑ a ∈ centre, if a ∈ omitted j then 1 else 0 :=
        Finset.sum_comm
      _ = _ := by
        exact Finset.sum_congr rfl fun j hj => (Finset.card_eq_sum_ite (inside j hj)).symm
  by_contra absent
  push Not at absent
  have lower : (∑ _a ∈ centre, 2) ≤
      ∑ a ∈ centre, (branches.filter fun j => a ∈ omitted j).card := by
    exact Finset.sum_le_sum (fun a ha => absent a ha)
  simp only [Finset.sum_const, Nat.nsmul_eq_mul, mul_comm _ 2] at lower
  omega

/-- The omission count selects two vertices meeting every label: one persists
off a single branch, and the other is common to that branch. -/
theorem exists_two_vertices_meeting_centroid_branches
    {V I : Type*} [DecidableEq V] (centre : Finset V) (branches : Finset I)
    (labels : I → Finset (Finset V))
    (branchVertex : ∀ j ∈ branches, ∃ b : V, ∀ s ∈ labels j, b ∈ s)
    (budget : (∑ j ∈ branches, (centre.filter fun a => ∃ s ∈ labels j, a ∉ s).card)
      < 2 * centre.card) :
    ∃ a ∈ centre, ∃ b : V, ∀ j ∈ branches, ∀ s ∈ labels j, a ∈ s ∨ b ∈ s := by
  classical
  let omitted (j : I) := centre.filter fun a => ∃ s ∈ labels j, a ∉ s
  obtain ⟨a, ha, hcount⟩ := exists_mem_card_omitting_branches_le_one
    centre branches omitted (fun j _ => Finset.filter_subset _ _) budget
  by_cases hchoice : ∃ j ∈ branches, a ∈ omitted j
  · obtain ⟨j, hj, hjA⟩ := hchoice
    obtain ⟨b, hb⟩ := branchVertex j hj
    refine ⟨a, ha, b, ?_⟩
    intro i hi s hs
    by_cases has : a ∈ s
    · exact Or.inl has
    · have hiA : a ∈ omitted i := Finset.mem_filter.mpr ⟨ha, s, hs, has⟩
      have equal : i = j := Finset.card_le_one.mp hcount i
        (Finset.mem_filter.mpr ⟨hi, hiA⟩) j (Finset.mem_filter.mpr ⟨hj, hjA⟩)
      subst i
      exact Or.inr (hb s hs)
  · refine ⟨a, ha, a, ?_⟩
    intro i hi s hs
    left
    by_contra has
    exact hchoice ⟨i, hi, Finset.mem_filter.mpr ⟨ha, s, hs, has⟩⟩

end D5.S3.Topology.StableCategory.CentroidOmission
