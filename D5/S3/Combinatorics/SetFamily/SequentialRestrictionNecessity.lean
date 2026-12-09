/- GID: D5/S3/Combinatorics/SetFamily/SequentialRestrictionNecessity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SetFamily/SequentialRestrictionNecessity
   mirror-E: none(waiver:general-structural-theorem)
   anchors: []
   utility: none
   digest: Universal sequential preservation characterizes finite connected covers. -/

/- Source: Atserias--Kolaitis, ICDT 2026, Theorems 14--15 and Corollary 16,
   DOI 10.4230/LIPIcs.ICDT.2026.16, CC BY 4.0.
   The arbitrary-scope restriction-system formulation uses a Boolean separator. -/

import D5.S3.Combinatorics.SetFamily.SequentialRestriction
import D5.S3.ConceptDynamics.SpacetimeWorld.NaturalJoin
import Mathlib.Data.Set.UnionLift

/-! Operational necessity for sequential preservation on arbitrary scope families. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.SetFamily.SequentialRestrictionNecessity

open Set SequentialRestriction WeakGammaCycleCover
open D5.S3.ConceptDynamics.SpacetimeWorld

universe u v

/-- Every bounded sequential evaluation preserves every input and agrees with
the next input on the complete overlap, under all original attachments. -/
def UniversalSequentialPreservation {V : Type u} (H : Set (Set V)) : Prop :=
  ∀ (R : RestrictionSystem.{u, v} V) (n : ℕ) (X : ℕ → Set V)
    (r : ∀ i, i < n → R.Data (X i)),
    (∀ i < n, X i ∈ H) →
    (∀ (i : ℕ) (hi : i < n) (k : ℕ) (hk : k < n), i < k →
      R.restrict inter_subset_left (r i hi) = R.restrict inter_subset_right (r k hk)) →
    (∀ t, 1 ≤ t → t < n → (X t ∩ prefixUnion X t).Nonempty) →
    (∀ (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) (i : ℕ) (hij : i < j),
      R.restrict (scope_in_prefix X hij) (evaluate R X r j hj hjn) =
        r i (lt_of_lt_of_le hij hjn)) ∧
    (∀ (j : ℕ) (hj : 1 ≤ j) (hjn : j < n),
      R.restrict inter_subset_left (evaluate R X r j hj hjn.le) =
        R.restrict inter_subset_right (r j hjn))

private abbrev Tuple (A : Set (Fin 2)) := A → Bool

private abbrev restrictTuple {A B : Set (Fin 2)} (h : A ⊆ B) : Tuple B → Tuple A :=
  Set.domRestrict₂ (π := fun _ : Fin 2 => Bool) h

private def project {A B : Set (Fin 2)} (h : A ⊆ B) (r : Set (Tuple B)) :
    Set (Tuple A) := restrictTuple h '' r

private theorem glue {A B : Set (Fin 2)} (f : Tuple A) (g : Tuple B)
    (h : restrictTuple inter_subset_left f = restrictTuple inter_subset_right g) :
    ∃ w : Tuple (A ∪ B), restrictTuple subset_union_left w = f ∧
      restrictTuple subset_union_right w = g := by
  let S : Bool → Set (Fin 2) := fun b => if b then B else A
  let F : (b : Bool) → Tuple (S b)
    | false => f
    | true => g
  have agree : ∀ (i j : Bool) (x : Fin 2) (hi : x ∈ S i) (hj : x ∈ S j),
      F i ⟨x, hi⟩ = F j ⟨x, hj⟩ := by
    intro i j x hi hj
    cases i <;> cases j
    · rfl
    · exact congrFun h ⟨x, hi, hj⟩
    · exact (congrFun h ⟨x, hj, hi⟩).symm
    · rfl
  have cover : A ∪ B ⊆ ⋃ b, S b := by
    intro x hx
    rcases hx with hx | hx
    · exact mem_iUnion.mpr ⟨false, hx⟩
    · exact mem_iUnion.mpr ⟨true, hx⟩
  refine ⟨Set.iUnionLift S F agree (A ∪ B) cover, ?_, ?_⟩
  · funext x
    exact Set.iUnionLift_mk (S := S) (f := F) (hf := agree) (hT := cover)
      (i := false) x (Or.inl x.property)
  · funext x
    exact Set.iUnionLift_mk (S := S) (f := F) (hf := agree) (hT := cover)
      (i := true) x (Or.inr x.property)

private theorem join_marginals (A B : Set (Fin 2)) (r : Set (Tuple A))
    (s : Set (Tuple B)) (h : project inter_subset_left r = project inter_subset_right s) :
    project subset_union_left (NaturalJoin.naturalJoin (V := fun _ : Fin 2 => Bool) A B r s) = r ∧
      project subset_union_right
        (NaturalJoin.naturalJoin (V := fun _ : Fin 2 => Bool) A B r s) = s := by
  have maps := (NaturalJoin.naturalJoin_greatest (V := fun _ : Fin 2 => Bool) A B r s).1
  constructor
  · apply Set.Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      exact maps.1 hw
    · intro f hf
      have : restrictTuple inter_subset_left f ∈ project inter_subset_right s := by
        rw [← h]
        exact ⟨f, hf, rfl⟩
      obtain ⟨g, hg, hgf⟩ := this
      obtain ⟨w, hwf, hwg⟩ := glue f g hgf.symm
      refine ⟨w, ⟨?_, ?_⟩, hwf⟩
      · change restrictTuple subset_union_left w ∈ r
        rwa [hwf]
      · change restrictTuple subset_union_right w ∈ s
        rwa [hwg]
  · apply Set.Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      exact maps.2 hw
    · intro g hg
      have : restrictTuple inter_subset_right g ∈ project inter_subset_left r := by
        rw [h]
        exact ⟨g, hg, rfl⟩
      obtain ⟨f, hf, hfg⟩ := this
      obtain ⟨w, hwf, hwg⟩ := glue f g hfg
      refine ⟨w, ⟨?_, ?_⟩, hwg⟩
      · change restrictTuple subset_union_left w ∈ r
        rwa [hwf]
      · change restrictTuple subset_union_right w ∈ s
        rwa [hwg]

private def trace {V : Type u} (c : Fin 2 → V) (A : Set V) : Set (Fin 2) :=
  {i | c i ∈ A}

private theorem trace_mono {V : Type u} (c : Fin 2 → V) {A B : Set V} (h : A ⊆ B) :
    trace c A ⊆ trace c B := fun _ hx => h hx

private def relationSystem {V : Type u} (c : Fin 2 → V) : RestrictionSystem.{u, v} V where
  Data A := ULift.{v} (Set (Tuple (trace c A)))
  restrict h r := ⟨project (trace_mono c h) r.down⟩
  restrict_id A r := by
    apply ULift.ext
    have hid : restrictTuple (trace_mono c (Subset.refl A)) =
        (id : Tuple (trace c A) → Tuple (trace c A)) := by
      funext f x
      simpa only [restrictTuple, Set.domRestrict₂_def, id_eq] using
        congrArg f (show (⟨x.val, trace_mono c (Subset.refl A) x.property⟩ : trace c A) = x
          from Subtype.ext rfl)
    change project (trace_mono c (Subset.refl A)) r.down = r.down
    simpa only [project, hid] using Set.image_id r.down
  restrict_comp hAB hBC r := by
    apply ULift.ext
    change restrictTuple _ '' (restrictTuple _ '' r.down) =
      restrictTuple _ '' r.down
    rw [Set.image_image]
    rfl
  merge A B r s := ⟨NaturalJoin.naturalJoin (V := fun _ : Fin 2 => Bool)
    (trace c A) (trace c B) r.down s.down⟩
  merge_law A B r s h := by
    obtain ⟨hl, hr⟩ := join_marginals (trace c A) (trace c B) r.down s.down
      (congrArg ULift.down h)
    exact ⟨ULift.ext hl, ULift.ext hr⟩

end D5.S3.Combinatorics.SetFamily.SequentialRestrictionNecessity
