/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/OneExceptionSubcoverOrder
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/OneExceptionSubcoverOrder
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The one-exception change bound survives increasing row restriction and regrouping. -/
import D5.S3.Combinatorics.Polycubes.IntervalThresholdObstruction

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionSubcoverOrder

open Finset
open IntervalRowFiber IntervalThresholdObstruction MembershipParityFill

/-- Restrict the exceptional mask to the subcover, and reselect a varying group if
its retained column is constant and two retained rows differ. -/
theorem retained_order_one_exception {k m n : ℕ}
    {M N : Finset (Finset (Fin k))}
    (rows : Fin (m + 1) → ↥M) (retained : Fin (n + 1) → ↥N)
    (pick : Fin (n + 1) ↪o Fin (m + 1))
    (subset : N ⊆ M)
    (row_eq : ∀ i, (retained i).val = (rows (pick i)).val)
    (exception : ↥(groups M))
    (regular : ∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2) :
    (∃ image : ↥(groups N),
      (∀ i, groupMember retained i image = groupMember rows (pick i) exception) ∧
      (∀ g, g ≠ image → (changes (groupMember retained) g).card ≤ 2) ∧
      ((∀ i, groupMember retained i image = groupMember retained 0 image) →
        ∀ g, (changes (groupMember retained) g).card ≤ 2)) ∧
    ((∃ i, retained i ≠ retained 0) →
      ∃ e : ↥(groups N), (∃ i, groupMember retained i e ≠ groupMember retained 0 e) ∧
        ∀ g, g ≠ e → (changes (groupMember retained) g).card ≤ 2) := by
  have restrict_mask (a : Fin k) : N ∩ mask M a = mask N a := by
    ext S
    simp only [mem_inter, mask, mem_filter]
    exact ⟨fun ⟨hN, _, ha⟩ => ⟨hN, ha⟩, fun ⟨hN, ha⟩ => ⟨hN, subset hN, ha⟩⟩
  let project (g : ↥(groups M)) : ↥(groups N) := ⟨N ∩ g.val, by
    obtain ⟨a, _, ha⟩ := mem_image.mp g.property
    rw [← ha, restrict_mask]
    exact mem_image_of_mem _ (mem_univ a)⟩
  have lifts (g : ↥(groups N)) : ∃ old, project old = g := by
    obtain ⟨a, _, ha⟩ := mem_image.mp g.property
    exact ⟨⟨mask M a, mem_image_of_mem _ (mem_univ a)⟩,
      Subtype.ext ((restrict_mask a).trans ha)⟩
  have bits (i : Fin (n + 1)) (g : ↥(groups M)) :
      groupMember retained i (project g) = groupMember rows (pick i) g := by
    simp only [groupMember, project, mem_inter, (retained i).property, true_and]
    rw [row_eq i]
  have other_bound (g : ↥(groups N)) (other : g ≠ project exception) :
      (changes (groupMember retained) g).card ≤ 2 := by
    obtain ⟨old, rfl⟩ := lifts g
    have ordinary : old ≠ exception := fun eq => other (congrArg project eq)
    have bound := (restrict_changes (fun i => groupMember rows i old) pick).trans
      (regular old ordinary)
    simpa only [changes, bits] using bound
  have all_bounds
      (constant : ∀ i, groupMember retained i (project exception) =
        groupMember retained 0 (project exception)) (g : ↥(groups N)) :
      (changes (groupMember retained) g).card ≤ 2 := by
    by_cases eq : g = project exception
    · subst g
      simp [changes, constant]
    · exact other_bound g eq
  refine ⟨⟨project exception, fun i => bits i exception, other_bound, all_bounds⟩, ?_⟩
  rintro ⟨i, distinct⟩
  by_cases varies : ∃ j, groupMember retained j (project exception) ≠
      groupMember retained 0 (project exception)
  · exact ⟨project exception, varies, other_bound⟩
  · push_neg at varies
    have separated : ∃ e, groupMember retained i e ≠ groupMember retained 0 e := by
      by_contra! same
      apply distinct
      apply Subtype.ext
      ext a
      let g : ↥(groups N) := ⟨mask N a, mem_image_of_mem _ (mem_univ a)⟩
      simpa only [groupMember, g, mask, mem_filter, (retained i).property,
        (retained 0).property, true_and, decide_eq_decide] using same g
    obtain ⟨e, he⟩ := separated
    exact ⟨e, ⟨i, he⟩, fun g _ => all_bounds varies g⟩

end D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionSubcoverOrder
