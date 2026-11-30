/- GID: D5/S3/Topology/RelativeSubdivision/RelativeDerivedTipDeletion
   generality: G
   mirror-B: D5/B/S3/Topology/RelativeSubdivision/RelativeDerivedTipDeletion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Deleting a singleton exterior label permits removal of its vertex from every carrier. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Topology.RelativeSubdivision.RelativeDerivedDominatedDeletion

/-! The relative derived complex without the label of an exterior singleton
strongly collapses to the relative derivation of the source deletion. -/

set_option autoImplicit false

namespace D5.S3.Topology.RelativeSubdivision.RelativeDerivedTipDeletion

open RelativeDerivedContiguity (OutsideFace relativeDerived)
open RelativeDerivedDominatedDeletion (carrierSupport retainedVertices mem_retainedVertices)
open StableCategory.SupportedVertexFold (Delete)
open Relation (ReflTransGen)
open private carrierLabels mem_carrierLabels keepLabels mem_keepLabels
  disjSum_erase_label delete_by_rank old_part_avoids carrier_card_lt
  insert_label_face insert_old_face from D5.S3.Topology.RelativeSubdivision.RelativeDerivedDominatedDeletion

variable {V : Type*} [DecidableEq V] [Finite V]
variable {L A : PreAbstractSimplicialComplex V}

/-- Once the exterior singleton is deleted, every remaining carrier containing
its vertex can be folded onto the erased carrier or onto a retained vertex. -/
theorem delete_carriers_after_singleton {S : Finset V} {x : V}
    (hxL : ({x} : Finset V) ∈ L) (hxA : ({x} : Finset V) ∉ A) :
    ReflTransGen (Delete (relativeDerived L A))
      ((carrierSupport L A S).erase (Sum.inr ⟨{x}, hxL, hxA⟩))
      (carrierSupport L A (S.erase x)) := by
  classical
  let tip : OutsideFace L A := ⟨{x}, hxL, hxA⟩
  let R := retainedVertices A
  let E₀ := (carrierLabels L A S).erase tip
  let drop (p : OutsideFace L A) := x ∈ p.val
  have hend : keepLabels E₀ drop = carrierLabels L A (S.erase x) := by
    ext p
    rw [mem_keepLabels, mem_carrierLabels, Finset.subset_erase]
    constructor
    · rintro ⟨hp, hxp⟩
      exact ⟨mem_carrierLabels.mp (Finset.mem_erase.mp hp).2, hxp⟩
    · rintro ⟨hpS, hxp⟩
      have hne : p ≠ tip := by
        intro h
        subst p
        exact hxp (Finset.mem_singleton_self x)
      exact ⟨Finset.mem_erase.mpr ⟨hne, mem_carrierLabels.mpr hpS⟩, hxp⟩
  rw [show carrierSupport L A S = R.disjSum (carrierLabels L A S) from rfl,
    ← disjSum_erase_label R (carrierLabels L A S) tip,
    show carrierSupport L A (S.erase x) = R.disjSum (carrierLabels L A (S.erase x)) from rfl,
    ← hend]
  apply delete_by_rank R E₀ drop (fun p => p.val.card)
  intro E hE hkeep p hp hxp hmin
  have hpne := (Finset.mem_erase.mp (hE hp)).1
  have hpS := mem_carrierLabels.mp (Finset.mem_erase.mp (hE hp)).2
  have hqne : (p.val.erase x).Nonempty := by
    by_contra hn
    apply hpne
    apply Subtype.ext
    exact Finset.Subset.antisymm
      (fun v hv => Finset.mem_singleton.mpr <| by
        by_contra hvx
        exact hn ⟨v, Finset.mem_erase.mpr ⟨hvx, hv⟩⟩)
      (Finset.singleton_subset_iff.mpr hxp)
  have smaller_avoids {r : OutsideFace L A} (hrE : r ∈ E) (hrp : r ≤ p) (hne : r ≠ p) :
      x ∉ r.val := fun hxr =>
    (not_le_of_gt (carrier_card_lt hrp hne)) (hmin r hrE hxr)
  by_cases hqA : p.val.erase x ∈ A
  · obtain ⟨y, hy⟩ := hqne
    have hyA : ({y} : Finset V) ∈ A :=
      (A.isRelLowerSet_faces hqA).2 (Finset.singleton_subset_iff.mpr hy)
        (Finset.singleton_nonempty y)
    refine ⟨Sum.inr p, Sum.inl y, Finset.inr_mem_disjSum.mpr hp,
      Finset.inl_mem_disjSum.mpr (mem_retainedVertices.mpr hyA), by simp,
      disjSum_erase_label _ _ _, ?_⟩
    intro F hF hFE hpF
    have hpflag : p ∈ F.toRight := Finset.mem_toRight.mpr hpF
    have hold : F.toLeft ⊆ p.val.erase x :=
      Finset.subset_erase.mpr ⟨hF.2.2.2 p hpflag, old_part_avoids hxA hF⟩
    apply insert_old_face hF
      ((A.isRelLowerSet_faces hqA).2 (Finset.insert_subset hy hold)
        (Finset.insert_nonempty _ _))
    intro r hr
    by_cases hrp : r = p
    · simpa only [hrp] using Finset.mem_of_mem_erase hy
    rcases hF.2.2.1 hpflag hr (Ne.symm hrp) with hpr | hrp'
    · exact hpr (Finset.mem_of_mem_erase hy)
    have hrE := (Finset.subset_disjSum.mp hFE).2 hr
    exact (r.property.2 ((A.isRelLowerSet_faces hqA).2
      (Finset.subset_erase.mpr ⟨hrp', smaller_avoids hrE hrp' hrp⟩)
      (L.isRelLowerSet_faces r.property.1).1)).elim
  · let q : OutsideFace L A := ⟨p.val.erase x,
      (L.isRelLowerSet_faces p.property.1).2 (Finset.erase_subset _ _) hqne, hqA⟩
    have hxq : x ∉ q.val := Finset.notMem_erase _ _
    have hne : q ≠ tip := fun h => hxq (h.symm ▸ (Finset.mem_singleton_self x : x ∈ tip.val))
    have hqE : q ∈ E := hkeep (mem_keepLabels.mpr
      ⟨Finset.mem_erase.mpr ⟨hne, mem_carrierLabels.mpr ((Finset.erase_subset _ _).trans hpS)⟩,
        hxq⟩)
    have hqp : q ≠ p := fun h => hxq (h.symm ▸ hxp)
    have hqp' : q ≤ p := Finset.erase_subset _ _
    refine ⟨Sum.inr p, Sum.inr q, Finset.inr_mem_disjSum.mpr hp,
      Finset.inr_mem_disjSum.mpr hqE, fun h => hqp (Sum.inr.inj h),
      disjSum_erase_label _ _ _, ?_⟩
    intro F hF hFE hpF
    have hpflag : p ∈ F.toRight := Finset.mem_toRight.mpr hpF
    apply insert_label_face hF
      (Finset.subset_erase.mpr ⟨hF.2.2.2 p hpflag, old_part_avoids hxA hF⟩)
    intro r hr
    by_cases hrp : r = p
    · exact Or.inl (hrp.symm ▸ hqp')
    rcases hF.2.2.1 hpflag hr (Ne.symm hrp) with hpr | hrp'
    · exact Or.inl (hqp'.trans hpr)
    have hrE := (Finset.subset_disjSum.mp hFE).2 hr
    exact Or.inr (Finset.subset_erase.mpr ⟨hrp', smaller_avoids hrE hrp' hrp⟩)

end D5.S3.Topology.RelativeSubdivision.RelativeDerivedTipDeletion
