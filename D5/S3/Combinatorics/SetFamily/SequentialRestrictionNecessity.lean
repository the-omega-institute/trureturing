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
import D5.S3.ConceptDynamics.Observation.HistoryPayloadFactorization

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.SetFamily.SequentialRestrictionNecessity

open Set SequentialRestriction WeakGammaCycleCover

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

private def project {A B : Set (Fin 2)} (h : A ⊆ B) (r : Set (Tuple B)) :
    Set (Tuple A) := Set.domRestrict₂ h '' r

private theorem glue {A B : Set (Fin 2)} (f : Tuple A) (g : Tuple B)
    (h : Set.domRestrict₂ inter_subset_left f = Set.domRestrict₂ inter_subset_right g) :
    ∃ w : Tuple (A ∪ B), Set.domRestrict₂ subset_union_left w = f ∧
      Set.domRestrict₂ subset_union_right w = g := by
  let S : Bool → Set (Fin 2) := fun b => if b then B else A
  let C : Set Bool := {false}
  let Γ : (b : Bool) → Set (Tuple (S b)) := fun _ => Set.univ
  have hA : HistoryPayloadFactorization.componentScope S C = A := by
    ext x
    simp [HistoryPayloadFactorization.componentScope, S, C]
  have hB : HistoryPayloadFactorization.componentScope S Cᶜ = B := by
    ext x
    simp [HistoryPayloadFactorization.componentScope, S, C, Bool.exists_bool]
  have hU : HistoryPayloadFactorization.componentScope S Set.univ = A ∪ B := by
    ext x
    simp [HistoryPayloadFactorization.componentScope, S, Bool.exists_bool, or_comm]
  have bound : ∀ (a : HistoryPayloadFactorization.Assignment (fun _ : Fin 2 => Bool)
        (HistoryPayloadFactorization.componentScope S C))
      (b : HistoryPayloadFactorization.Assignment (fun _ : Fin 2 => Bool)
        (HistoryPayloadFactorization.componentScope S Cᶜ)),
      Set.domRestrict₂ inter_subset_left a = Set.domRestrict₂ inter_subset_right b →
      ∃ w : HistoryPayloadFactorization.Assignment (fun _ : Fin 2 => Bool)
          (HistoryPayloadFactorization.componentScope S Set.univ),
        Set.domRestrict₂ (fun _ ⟨n, _, hx⟩ => ⟨n, Set.mem_univ n, hx⟩) w = a ∧
        Set.domRestrict₂ (fun _ ⟨n, _, hx⟩ => ⟨n, Set.mem_univ n, hx⟩) w = b := by
    intro a b hab
    let ar : HistoryPayloadFactorization.rawJoin (fun _ : Fin 2 => Bool) S Γ C :=
      ⟨a, fun _ _ => Set.mem_univ _⟩
    let br : HistoryPayloadFactorization.rawJoin (fun _ : Fin 2 => Bool) S Γ Cᶜ :=
      ⟨b, fun _ _ => Set.mem_univ _⟩
    have hc : br ∈ HistoryPayloadFactorization.compatibleCompletions
        (fun _ : Fin 2 => Bool) S Γ C ar := hab.symm
    obtain ⟨w, _, hwA, hwB⟩ := HistoryPayloadFactorization.compatible_union_restrictions
      (fun _ : Fin 2 => Bool) S Γ C ar br hc
    exact ⟨w.val, congrArg Subtype.val hwA, congrArg Subtype.val hwB⟩
  simpa only [hA, hB, hU] using bound f g h

private theorem join_marginals (A B : Set (Fin 2)) (r : Set (Tuple A))
    (s : Set (Tuple B)) (h : project inter_subset_left r = project inter_subset_right s) :
    project subset_union_left (NaturalJoin.naturalJoin A B r s) = r ∧
      project subset_union_right (NaturalJoin.naturalJoin A B r s) = s := by
  have maps := (NaturalJoin.naturalJoin_greatest A B r s).1
  constructor
  · apply Set.Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      exact maps.1 hw
    · intro f hf
      have : Set.domRestrict₂ inter_subset_left f ∈ project inter_subset_right s := by
        rw [← h]
        exact ⟨f, hf, rfl⟩
      obtain ⟨g, hg, hgf⟩ := this
      obtain ⟨w, hwf, hwg⟩ := glue f g hgf.symm
      exact ⟨w, ⟨hwf ▸ hf, hwg ▸ hg⟩, hwf⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      exact maps.2 hw
    · intro g hg
      have : Set.domRestrict₂ inter_subset_right g ∈ project inter_subset_left r := by
        rw [h]
        exact ⟨g, hg, rfl⟩
      obtain ⟨f, hf, hfg⟩ := this
      obtain ⟨w, hwf, hwg⟩ := glue f g hfg
      exact ⟨w, ⟨hwf ▸ hf, hwg ▸ hg⟩, hwg⟩

private def trace {V : Type u} (c : Fin 2 → V) (A : Set V) : Set (Fin 2) :=
  {i | c i ∈ A}

private def trace_mono {V : Type u} (c : Fin 2 → V) {A B : Set V} (h : A ⊆ B) :
    trace c A ⊆ trace c B := fun _ hx => h hx

private def relationSystem {V : Type u} (c : Fin 2 → V) : RestrictionSystem.{u, v} V where
  Data A := ULift.{v} (Set (Tuple (trace c A)))
  restrict h r := ⟨project (trace_mono c h) r.down⟩
  restrict_id A r := by
    apply ULift.ext
    change (fun x : Tuple (trace c A) => x) '' r.down = r.down
    exact Set.image_id _
  restrict_comp hAB hBC r := by
    apply ULift.ext
    exact (Set.image_image _ _ _).trans
      (congrArg (fun f => f '' r.down) (Set.domRestrict₂_comp_domRestrict₂ _ _))
  merge A B r s := ⟨NaturalJoin.naturalJoin (trace c A) (trace c B) r.down s.down⟩
  merge_law A B r s h := by
    obtain ⟨hl, hr⟩ := join_marginals (trace c A) (trace c B) r.down s.down
      (congrArg ULift.down h)
    exact ⟨ULift.ext hl, ULift.ext hr⟩

end D5.S3.Combinatorics.SetFamily.SequentialRestrictionNecessity
