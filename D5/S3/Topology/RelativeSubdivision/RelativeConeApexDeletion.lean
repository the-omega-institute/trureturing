/- GID: D5/S3/Topology/RelativeSubdivision/RelativeConeApexDeletion
   generality: G
   mirror-B: D5/B/S3/Topology/RelativeSubdivision/RelativeConeApexDeletion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The complement of the distinguished apex strongly collapses to the retained base. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Topology.RelativeConeRigidity
import D5.S3.Topology.RelativeSubdivision.RelativeDerivedTipDeletion

/-! The complement of the distinguished apex retracts to the retained
base by dominated deletions at every relative subdivision depth. -/

set_option autoImplicit false

namespace D5.S3.Topology.RelativeSubdivision.RelativeConeApexDeletion

open D5.S3.Geometry.FiniteRelativeSimplicialCollapse
  (Fresh cone base_le_cone apex_mem_cone)
open D5.S3.Topology.RelativeDerivedContiguity
open D5.S3.Topology.RelativeConeRigidity (relativeConeAtDepth)
open RelativeDerivedDominatedDeletion
  (carrierSupport retainedVertices mem_retainedVertices relativeDerived_deletions_of_delete)
open RelativeDerivedTipDeletion (delete_carriers_after_singleton)
open D5.S3.Topology.StableCategory.SupportedVertexFold (Delete)
open Relation (ReflTransGen)

open private mem_retainedBase_iff from D5.S3.Topology.RelativeDerivedContiguity

noncomputable section

attribute [local instance] Classical.propDecidable
attribute [local instance 10] Classical.decEq

variable {V : Type*} {L A : PreAbstractSimplicialComplex V}

private theorem left_singleton_face (v : V) :
    ({Sum.inl v} : Finset (V ⊕ OutsideFace L A)) ∈ relativeDerived L A ↔
      ({v} : Finset V) ∈ A := by
  have hl : ({Sum.inl v} : Finset (V ⊕ OutsideFace L A)).toLeft = {v} := by
    ext x
    simp [Finset.mem_toLeft]
  have hr : ({Sum.inl v} : Finset (V ⊕ OutsideFace L A)).toRight = ∅ := by
    ext x
    simp [Finset.mem_toRight]
  constructor
  · intro h
    have hne : ({Sum.inl v} : Finset (V ⊕ OutsideFace L A)).toLeft.Nonempty :=
      hl.symm ▸ Finset.singleton_nonempty v
    simpa only [hl] using h.2.1 hne
  · intro h
    apply retainedBase_le L A
    exact mem_retainedBase_iff.mpr ⟨hl.symm ▸ h, hr⟩

private theorem right_singleton_face (p : OutsideFace L A) :
    ({Sum.inr p} : Finset (V ⊕ OutsideFace L A)) ∈ relativeDerived L A := by
  have hl : ({Sum.inr p} : Finset (V ⊕ OutsideFace L A)).toLeft = ∅ := by
    ext x
    simp [Finset.mem_toLeft]
  have hr : ({Sum.inr p} : Finset (V ⊕ OutsideFace L A)).toRight = {p} := by
    ext x
    simp [Finset.mem_toRight]
  refine ⟨Finset.singleton_nonempty _, ?_⟩
  simp [mixedSimplex, hl, hr, IsChain, Set.Pairwise]

private theorem right_singleton_not_retained (p : OutsideFace L A) :
    ({Sum.inr p} : Finset (V ⊕ OutsideFace L A)) ∉ retainedBase L A := by
  intro h
  have hmem : p ∈ ({Sum.inr p} : Finset (V ⊕ OutsideFace L A)).toRight :=
    Finset.mem_toRight.mpr (Finset.mem_singleton_self _)
  simp only [(mem_retainedBase_iff.mp h).2, Finset.notMem_empty] at hmem

private theorem full_support_derived [Finite V] :
    carrierSupport L A (retainedVertices L) = retainedVertices (relativeDerived L A) := by
  ext (v | p)
  · simpa only [RelativeDerivedDominatedDeletion.inl_mem_carrierSupport, mem_retainedVertices]
      using (left_singleton_face (L := L) (A := A) v).symm
  · simp only [RelativeDerivedDominatedDeletion.inr_mem_carrierSupport, mem_retainedVertices,
      right_singleton_face, iff_true]
    intro v hv
    exact mem_retainedVertices.mpr ((L.isRelLowerSet_faces p.property.1).2
      (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty _))

private theorem base_support_derived [Finite V]
    (full : ∀ s ∈ L, (∀ v ∈ s, ({v} : Finset V) ∈ A) → s ∈ A) :
    carrierSupport L A (retainedVertices A) = retainedVertices (retainedBase L A) := by
  ext (v | p)
  · simp only [RelativeDerivedDominatedDeletion.inl_mem_carrierSupport, mem_retainedVertices]
    constructor
    · intro h
      apply mem_retainedBase_iff.mpr
      constructor
      · have he : ({Sum.inl v} : Finset (V ⊕ OutsideFace L A)).toLeft = {v} := by
          ext x
          simp [Finset.mem_toLeft]
        rw [he]
        exact h
      · ext x
        simp [Finset.mem_toRight]
    · intro h
      exact (left_singleton_face (L := L) (A := A) v).mp (retainedBase_le L A h)
  · simp only [RelativeDerivedDominatedDeletion.inr_mem_carrierSupport, mem_retainedVertices,
      right_singleton_not_retained, iff_false]
    intro hp
    exact p.property.2 (full p.val p.property.1
      (fun v hv => mem_retainedVertices.mp (hp hv)))

private theorem deletion_path_subset {S T : Finset V} (h : ReflTransGen (Delete L) S T) :
    T ⊆ S := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | tail _ hd ih =>
    obtain ⟨x, _, _, _, _, rfl, _⟩ := hd
    exact (Finset.erase_subset _ _).trans ih

private theorem lift_deletion_path [Finite V] {S T : Finset V}
    (h : ReflTransGen (Delete L) S T) (hbase : retainedVertices A ⊆ T) :
    ReflTransGen (Delete (relativeDerived L A)) (carrierSupport L A S)
      (carrierSupport L A T) := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head hd ht ih =>
    exact (relativeDerived_deletions_of_delete hd
      (hbase.trans (deletion_path_subset ht))).trans ih

variable [Fintype V]

private theorem finite_depth (o : V) (J : PreAbstractSimplicialComplex V) (n : ℕ) :
    Finite (relativeConeAtDepth o J n).labels := by
  induction n with
  | zero => exact inferInstanceAs (Finite V)
  | succ n ih =>
    let P := relativeConeAtDepth o J n
    have hfinite : Finite P.labels := ih
    change Finite (P.labels ⊕ OutsideFace P.ambient P.base)
    infer_instance

private theorem base_full_at_depth (o : V) (J : PreAbstractSimplicialComplex V)
    (fresh : Fresh o J) (n : ℕ) :
    ∀ s ∈ (relativeConeAtDepth o J n).ambient,
      (∀ v ∈ s, ({v} : Finset (relativeConeAtDepth o J n).labels) ∈
        (relativeConeAtDepth o J n).base) → s ∈ (relativeConeAtDepth o J n).base := by
  cases n with
  | zero =>
    change ∀ s : Finset V, s ∈ cone o J →
      (∀ v ∈ s, ({v} : Finset V) ∈ J) → s ∈ J
    intro s hs hold
    have hno : o ∉ s := fun ho => fresh _ (hold o ho) (Finset.mem_singleton_self _)
    have hface := hs.2
    rw [Finset.erase_eq_of_notMem hno] at hface
    exact hface.resolve_left hs.1.ne_empty
  | succ n =>
    exact retainedBase_full (relativeConeAtDepth o J n).ambient (relativeConeAtDepth o J n).base

/-- The exterior singleton over the preceding apex is the next distinguished apex. -/
def distinguishedApex (o : V) (J : PreAbstractSimplicialComplex V) (fresh : Fresh o J) :
    (n : ℕ) → {x : (relativeConeAtDepth o J n).labels //
      ({x} : Finset (relativeConeAtDepth o J n).labels) ∈ (relativeConeAtDepth o J n).ambient ∧
      ({x} : Finset (relativeConeAtDepth o J n).labels) ∉ (relativeConeAtDepth o J n).base}
  | 0 => ⟨o, apex_mem_cone o J, fun h => fresh _ h (Finset.mem_singleton_self _)⟩
  | n + 1 =>
    let P := relativeConeAtDepth o J n
    let x := distinguishedApex o J fresh n
    let p : OutsideFace P.ambient P.base := ⟨{x.val}, x.property⟩
    ⟨Sum.inr p, right_singleton_face p, right_singleton_not_retained p⟩

private theorem transfer_decEq {X : Type*} (P : DecidableEq X → Prop)
    (d e : DecidableEq X) (h : P d) : P e := by
  cases Subsingleton.elim d e
  exact h

/-- Removing the distinguished apex at any relative depth leaves an
ambient supported strong collapse onto the retained base. -/
theorem apex_complement_deletions (o : V) (J : PreAbstractSimplicialComplex V)
    (fresh : Fresh o J) (n : ℕ) :
    let P := relativeConeAtDepth o J n
    letI : Finite P.labels := finite_depth o J n
    ReflTransGen (Delete P.ambient)
      ((retainedVertices P.ambient).erase (distinguishedApex o J fresh n).val)
      (retainedVertices P.base) := by
  induction n with
  | zero =>
    change ReflTransGen (Delete (cone o J))
      ((retainedVertices (cone o J)).erase o) (retainedVertices J)
    have h : (retainedVertices (cone o J)).erase o = retainedVertices J := by
      ext v
      simp only [Finset.mem_erase, mem_retainedVertices]
      constructor
      · rintro ⟨hne, hv⟩
        have hnot : o ∉ ({v} : Finset V) := by simpa [eq_comm] using hne
        have h : ({v} : Finset V).erase o = {v} := Finset.erase_eq_of_notMem hnot
        exact (h ▸ hv.2).resolve_left (Finset.singleton_nonempty v).ne_empty
      · intro hv
        exact ⟨fun he => fresh _ hv (by simp [he]), base_le_cone o J hv⟩
    rw [h]
  | succ n ih =>
    let P := relativeConeAtDepth o J n
    have hfinite : Finite P.labels := finite_depth o J n
    let x := distinguishedApex o J fresh n
    let p : OutsideFace P.ambient P.base := ⟨{x.val}, x.property⟩
    have h₁ := delete_carriers_after_singleton
      (S := retainedVertices P.ambient) x.property.1 x.property.2
    have h₂ := lift_deletion_path (A := P.base) ih (Finset.Subset.rfl :
      retainedVertices P.base ⊆ retainedVertices P.base)
    rw [full_support_derived] at h₁
    rw [base_support_derived (base_full_at_depth o J fresh n)] at h₂
    let L' := relativeDerived P.ambient P.base
    let A' := retainedBase P.ambient P.base
    let apex : P.labels ⊕ OutsideFace P.ambient P.base := Sum.inr p
    change ReflTransGen (@Delete _ (Classical.decEq _) L')
      (@Finset.erase _ (Classical.decEq _) (retainedVertices L') apex)
      (retainedVertices A')
    exact transfer_decEq
      (fun d => ReflTransGen (@Delete _ d L')
        (@Finset.erase _ d (retainedVertices L') apex) (retainedVertices A'))
      (inferInstanceAs (DecidableEq (P.labels ⊕ OutsideFace P.ambient P.base)))
      (Classical.decEq _) (h₁.trans h₂)

end

end D5.S3.Topology.RelativeSubdivision.RelativeConeApexDeletion
