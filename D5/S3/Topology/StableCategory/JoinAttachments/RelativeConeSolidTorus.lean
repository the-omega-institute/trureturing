/- GID: D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeSolidTorus
   generality: I
   mirror-B: D5/B/S3/Topology/StableCategory/JoinAttachments/RelativeConeSolidTorus
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The staircase triangulation of a four-prism solid torus gives a stable two-cover. -/

import D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeEdgeLinkCover

/-! A twelve-vertex staircase triangulation of the four-cycle times a triangle
satisfies the conical edge-link criterion for the relative derived cone. -/

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeSolidTorus

open D5.S3.Geometry.FiniteRelativeSimplicialCollapse (Fresh cone)
open RelativeDerivedContiguity (relativeDerived)
open BarycentricGraphDistance (Face)
open OrdinaryCollarRetraction (colourComplex)
open OrdinarySubdivisionTransfer (finiteSpaceSubdivision)
open ConnectedCategoryGraft (HasCategoricalCover)
open RelativeConeEdgeLinkCover (AnchoredRedLinks two_cover_of_conical_edge_links)

abbrev Label := Fin 13

private def facets : List (Finset Label) :=
  [{0, 3, 4, 5}, {0, 1, 4, 5}, {0, 1, 2, 5},
   {3, 6, 7, 8}, {3, 4, 7, 8}, {3, 4, 5, 8},
   {6, 9, 10, 11}, {6, 7, 10, 11}, {6, 7, 8, 11},
   {9, 0, 1, 2}, {9, 10, 1, 2}, {9, 10, 11, 2}]

private def blueAnchors : List (Finset Label × Label) :=
  [({0, 2}, 1), ({0, 4}, 5), ({2, 10}, 9), ({4, 8}, 3), ({6, 8}, 7), ({6, 10}, 11)]

/-- The vertex with label 12 is reserved for the cone apex. -/
def solidTorus : PreAbstractSimplicialComplex Label where
  faces := {f | f.Nonempty ∧ ∃ g ∈ facets, f ⊆ g}
  isRelLowerSet_faces := by
    rintro f ⟨hne, g, hg, hfg⟩
    exact ⟨hne, fun s hsf hs => ⟨hs, g, hg, hsf.trans hfg⟩⟩

private def red (v : Label) : Bool :=
  decide (v ∈ ({1, 3, 5, 7, 9, 11} : Finset Label))

private def redPart (f : Finset Label) : Finset Label :=
  f.filter (fun v => red v = true)

private def bluePart (f : Finset Label) : Finset Label :=
  f.filter (fun v => (!red v) = true)

private theorem apex_absent : ∀ g ∈ facets, (12 : Label) ∉ g := by
  have h : facets.all (fun g => decide ((12 : Label) ∉ g)) = true := by decide +kernel
  exact fun g hg => of_decide_eq_true (List.all_eq_true.mp h g hg)

private theorem fresh : Fresh (12 : Label) solidTorus := by
  rintro f ⟨_, g, hg, hfg⟩ ha
  exact apex_absent g hg (hfg ha)

private theorem facet_colour_sizes : ∀ g ∈ facets,
    (redPart g).card = 2 ∧ (bluePart g).card = 2 := by
  have h : facets.all (fun g => decide ((redPart g).card = 2 ∧ (bluePart g).card = 2)) =
      true := by decide +kernel
  exact fun g hg => of_decide_eq_true (List.all_eq_true.mp h g hg)

private theorem facet_edge_anchors :
    ∀ g ∈ facets, ∃ a : Label, red a = true ∧
      ∀ f ∈ facets, bluePart g ⊆ f → a ∈ f := by
  have covered : facets.all (fun g => blueAnchors.any (fun p => decide (bluePart g = p.1))) =
      true := by decide +kernel
  have valid : blueAnchors.all (fun p => red p.2 &&
      facets.all (fun f => decide (p.1 ⊆ f → p.2 ∈ f))) = true := by decide +kernel
  intro g hg
  obtain ⟨p, hp, hmatch⟩ := List.any_eq_true.mp (List.all_eq_true.mp covered g hg)
  have heq : bluePart g = p.1 := of_decide_eq_true hmatch
  have ⟨hred, hfacets⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid p hp)
  refine ⟨p.2, hred, fun f hf hsub => ?_⟩
  have hanchor : p.1 ⊆ f → p.2 ∈ f := of_decide_eq_true (List.all_eq_true.mp hfacets f hf)
  exact hanchor (heq ▸ hsub)

private theorem red_size (f : Finset Label) (hf : f ∈ colourComplex solidTorus red) :
    f.card ≤ 2 := by
  obtain ⟨_, g, hg, hfg⟩ := hf.1
  have h : f ⊆ redPart g := fun v hv => Finset.mem_filter.mpr ⟨hfg hv, hf.2 v hv⟩
  exact (Finset.card_le_card h).trans_eq (facet_colour_sizes g hg).1

private theorem blue_size (f : Finset Label)
    (hf : f ∈ colourComplex solidTorus (fun v => !red v)) : f.card ≤ 2 := by
  obtain ⟨_, g, hg, hfg⟩ := hf.1
  have h : f ⊆ bluePart g := fun v hv => Finset.mem_filter.mpr ⟨hfg hv, hf.2 v hv⟩
  exact (Finset.card_le_card h).trans_eq (facet_colour_sizes g hg).2

-- The criterion uses classical equality for union and insertion.
private def HasAnchoredLinks [DecidableEq Label] : Prop :=
  ∀ b ∈ colourComplex solidTorus (fun v => !red v), b.card = 2 →
    ∃ a : Label, red a = true ∧
      ∀ s : Finset Label, (∀ x ∈ s, red x = true) →
        b ∪ s ∈ solidTorus → b ∪ insert a s ∈ solidTorus

private theorem links : @HasAnchoredLinks (instDecidableEqFin 13) := by
  intro b hb hsize
  obtain ⟨_, g, hg, hbg⟩ := hb.1
  have hsub : b ⊆ bluePart g := fun v hv => Finset.mem_filter.mpr ⟨hbg hv, hb.2 v hv⟩
  have beq : b = bluePart g :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq ((facet_colour_sizes g hg).2.trans hsize.symm))
  obtain ⟨a, ha, anchor⟩ := facet_edge_anchors g hg
  refine ⟨a, ha, ?_⟩
  rintro s _ ⟨hne, f, hf, hbf⟩
  have hbsub : b ⊆ f := Finset.subset_union_left.trans hbf
  have hs : s ⊆ f := Finset.subset_union_right.trans hbf
  have hab : a ∈ f := anchor f hf (beq ▸ hbsub)
  exact ⟨hne.mono (Finset.union_subset_union Finset.Subset.rfl (Finset.subset_insert a s)),
    f, hf, Finset.union_subset hbsub (Finset.insert_subset_iff.mpr ⟨hab, hs⟩)⟩

private theorem transportDecidableEq (P : DecidableEq Label → Prop)
    (d e : DecidableEq Label) (h : P d) : P e := by
  cases Subsingleton.elim d e
  exact h

private def HasStableCover [DecidableEq Label] : Prop :=
  let P := Face (relativeDerived (cone (12 : Label) solidTorus) solidTorus)
  ∃ depth : ℕ, @HasCategoricalCover (finiteSpaceSubdivision P (depth + 2)).1
    (finiteSpaceSubdivision P (depth + 2)).2 2

/-- Some ordinary subdivision of the relative cone admits two categorical lower sets. -/
theorem stable_two_cover :
    let P := Face (relativeDerived (cone (12 : Label) solidTorus) solidTorus)
    ∃ depth : ℕ, @HasCategoricalCover (finiteSpaceSubdivision P (depth + 2)).1
      (finiteSpaceSubdivision P (depth + 2)).2 2 := by
  have hlinks : AnchoredRedLinks solidTorus red := by
    change @HasAnchoredLinks (Classical.decEq Label)
    exact transportDecidableEq (@HasAnchoredLinks) (instDecidableEqFin 13) (Classical.decEq _) links
  change @HasStableCover (instDecidableEqFin 13)
  exact transportDecidableEq (@HasStableCover) (Classical.decEq Label) (instDecidableEqFin 13)
    (two_cover_of_conical_edge_links fresh red red_size blue_size hlinks)

end D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeSolidTorus
