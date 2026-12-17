/- GID: D5/S3/Combinatorics/Matroids/Bipartite/EndpointMatching
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Matroids/Bipartite/EndpointMatching
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Edge partitions and vertex covers have the same minimum cost in two endpoint matroids. -/

module

public import Mathlib.Combinatorics.Matroid.Rank.ENat

@[expose] public section

namespace D5.S3.Combinatorics.Matroids.Bipartite.EndpointMatching

variable {E L R : Type*}

noncomputable def endpointMatroid (f : E → L) : Matroid E :=
  (Matroid.freeOn Set.univ).comap f

noncomputable def splitCost (left : E → L) (right : E → R) (U : Set E) : ℕ :=
  ((endpointMatroid left).eRk U).toNat + ((endpointMatroid right).eRk Uᶜ).toNat

def Covers (left : E → L) (right : E → R) (A : Set L) (B : Set R) : Prop :=
  ∀ e, left e ∈ A ∨ right e ∈ B

private theorem endpoint_rank (f : E → L) (S : Set E) :
    ((endpointMatroid f).eRk S).toNat = (f '' S).ncard := by
  unfold endpointMatroid
  rw [Matroid.eRk_comap, Matroid.eRk_freeOn (Set.subset_univ _), Set.ncard_def]

private theorem endpoint_indep (f : E → L) (S : Set E) :
    (endpointMatroid f).Indep S ↔ Set.InjOn f S := by
  simp [endpointMatroid, Matroid.comap_indep_iff, Matroid.freeOn_indep_iff]

/-- A split gives a cover of equal cost. A cover gives a split of at most its cost. -/
theorem reduction [Finite L] [Finite R] (left : E → L) (right : E → R) :
    (∀ S, ((endpointMatroid left).eRk S).toNat = (left '' S).ncard ∧
      ((endpointMatroid right).eRk S).toNat = (right '' S).ncard ∧
      ((endpointMatroid left).Indep S ↔ Set.InjOn left S) ∧
      ((endpointMatroid right).Indep S ↔ Set.InjOn right S) ∧
      ((endpointMatroid left).Indep S ∧ (endpointMatroid right).Indep S ↔
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → left x ≠ left y ∧ right x ≠ right y)) ∧
    (∀ U, Covers left right (left '' U) (right '' Uᶜ) ∧
      splitCost left right U = (left '' U).ncard + (right '' Uᶜ).ncard) ∧
    (∀ A B, Covers left right A B → ∃ U, splitCost left right U ≤ A.ncard + B.ncard) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro S
    refine ⟨endpoint_rank left S, endpoint_rank right S,
      endpoint_indep left S, endpoint_indep right S, ?_⟩
    rw [endpoint_indep, endpoint_indep]
    constructor
    · rintro ⟨leftInj, rightInj⟩ x hx y hy hne
      exact ⟨fun eq => hne (leftInj hx hy eq), fun eq => hne (rightInj hx hy eq)⟩
    · intro matching
      constructor
      · intro x hx y hy eq
        by_contra hne
        exact (matching x hx y hy hne).1 eq
      · intro x hx y hy eq
        by_contra hne
        exact (matching x hx y hy hne).2 eq
  · intro U
    constructor
    · intro e
      by_cases h : e ∈ U
      · exact Or.inl (Set.mem_image_of_mem left h)
      · exact Or.inr (Set.mem_image_of_mem right h)
    · rw [splitCost, endpoint_rank, endpoint_rank]
  · intro A B cover
    let U : Set E := left ⁻¹' A
    have leftImage : left '' U ⊆ A := by
      rintro _ ⟨e, h, rfl⟩
      exact h
    have rightImage : right '' Uᶜ ⊆ B := by
      rintro _ ⟨e, h, rfl⟩
      exact (cover e).resolve_left h
    refine ⟨U, ?_⟩
    rw [splitCost, endpoint_rank, endpoint_rank]
    exact Nat.add_le_add (Set.ncard_le_ncard leftImage) (Set.ncard_le_ncard rightImage)

#print axioms reduction

end D5.S3.Combinatorics.Matroids.Bipartite.EndpointMatching
