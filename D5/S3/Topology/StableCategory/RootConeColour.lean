/- GID: D5/S3/Topology/StableCategory/RootConeColour
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/RootConeColour
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two faces covering the common vertices give a categorical colouring of a two-cone root. -/

import D5.S3.Topology.StableCategory.RootedColourCover

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.RootConeColour

open ConnectedCategoryGraft (Categorical)
open RootedColourCover (colourFaces)
open private singleton_mem categorical_in_cone from
  D5.S3.Topology.StableCategory.RootedColourCover

noncomputable section
local instance (priority := 2000) (X : Type*) : DecidableEq X := Classical.decEq X

variable {V : Type}

/-- Two cones admit an ambient categorical colouring if two faces, one
in each cone, cover their shared vertices. -/
theorem two_cones_categorical_colours {R C : PreAbstractSimplicialComplex V}
    {left right : Finset V} {a b : V}
    (leftR : left ∈ R) (rightC : right ∈ C)
    (shared : ∀ x, ({x} : Finset V) ∈ R → ({x} : Finset V) ∈ C →
      x ∈ left ∨ x ∈ right)
    (coneR : ∀ s ∈ R, insert a s ∈ R)
    (coneC : ∀ s ∈ C, insert b s ∈ C) :
    ∃ label : V → Fin 2, ∀ i, Categorical (colourFaces (R ⊔ C) (R ⊔ C) label i) := by
  classical
  let label (x : V) : Fin 2 :=
    if x ∈ left then 0 else if x ∈ right then 1 else if ({x} : Finset V) ∈ R then 0 else 1
  have first {x : V} (hxC : ({x} : Finset V) ∈ C) (hx : label x = 0) : x ∈ left := by
    by_contra hleft
    by_cases hright : x ∈ right
    · simp [label, hleft, hright] at hx
    by_cases hxR : ({x} : Finset V) ∈ R
    · exact (shared x hxR hxC).elim hleft hright
    · simp [label, hleft, hright, hxR] at hx
  have second {x : V} (hxR : ({x} : Finset V) ∈ R) (hx : label x = 1) : x ∈ right := by
    by_contra hright
    by_cases hleft : x ∈ left
    · simp [label, hleft] at hx
    · simp [label, hleft, hright, hxR] at hx
  have tipR : ({a} : Finset V) ∈ R :=
    singleton_mem (coneR _ leftR) (Finset.mem_insert_self _ _)
  have tipC : ({b} : Finset V) ∈ C :=
    singleton_mem (coneC _ rightC) (Finset.mem_insert_self _ _)
  refine ⟨label, ?_⟩
  intro i
  fin_cases i
  · refine categorical_in_cone le_sup_left a tipR coneR ?_
    intro s hs
    rcases (show s.val ∈ R ∨ s.val ∈ C from hs.1) with hR | hC
    · exact hR
    · exact (R.isRelLowerSet_faces leftR).2
        (fun x hx => first (singleton_mem hC hx) (of_decide_eq_true (hs.2 x hx)))
        (C.isRelLowerSet_faces hC).1
  · refine categorical_in_cone le_sup_right b tipC coneC ?_
    intro s hs
    rcases (show s.val ∈ R ∨ s.val ∈ C from hs.1) with hR | hC
    · exact (C.isRelLowerSet_faces rightC).2
        (fun x hx => second (singleton_mem hR hx) (of_decide_eq_true (hs.2 x hx)))
        (R.isRelLowerSet_faces hR).1
    · exact hC

open RelativeCoverNecessity (FixedOrderMaps RelativeOrderFence)
open InheritedDepthConeAttachment (FixedFence)
open Relation (EqvGen)

open private categorical_union_of_relative from
  D5.S3.Topology.StableCategory.RootedColourCover
open private categorical_union_of_disjoint_lower from
  D5.S3.Topology.StableCategory.DetachedApexMixedCone
open private map_fence from D5.S3.Topology.SubdivisionCategoricalCover

variable {P : Type} [PartialOrder P]

private theorem enlarge_fixed_region {A B E : Set P}
    (seam_le : E ⊆ A) (overlap : A ∩ B ⊆ E)
    (fence : RelativeOrderFence B E) : RelativeOrderFence B A := by
  obtain ⟨last, path, lands⟩ := fence
  let extend (f : FixedOrderMaps B E) : FixedOrderMaps B A :=
    ⟨f.val, fun s hs => f.property s (overlap ⟨hs, s.property⟩)⟩
  have start : extend (FixedOrderMaps.inclusion B E) =
      FixedOrderMaps.inclusion B A := Subtype.ext rfl
  have lifted : FixedFence (extend (FixedOrderMaps.inclusion B E)) (extend last) :=
    map_fence extend (fun _ _ h => .rel _ _ h) path
  rw [start] at lifted
  exact ⟨extend last, lifted, fun s => seam_le (lands s)⟩

/-- Attach a branch whose chosen colour contracts into a shared region of
the old cover and whose other colour avoids the old region of that colour. -/
theorem categorical_colours_union_of_relative_branch
    (old branch : Fin 2 → Set P) (chosen : Fin 2) (seam : Set P)
    (oldLower : ∀ i, IsLowerSet (old i)) (oldCat : ∀ i, Categorical (old i))
    (branchLower : ∀ i, IsLowerSet (branch i))
    (seam_le : seam ⊆ old chosen)
    (overlap : old chosen ∩ branch chosen ⊆ seam)
    (relative : RelativeOrderFence (branch chosen) seam)
    (separate : ∀ i, i ≠ chosen → Disjoint (old i) (branch i) ∧ Categorical (branch i))
    (connected : ∀ x y : P, EqvGen (· ≤ ·) x y) :
    ∀ i, IsLowerSet (old i ∪ branch i) ∧ Categorical (old i ∪ branch i) := by
  intro i
  refine ⟨(oldLower i).union (branchLower i), ?_⟩
  by_cases hi : i = chosen
  · subst i
    exact categorical_union_of_relative (oldLower chosen) (branchLower chosen)
      (oldCat chosen) (enlarge_fixed_region seam_le overlap relative)
  · obtain ⟨apart, cat⟩ := separate i hi
    exact categorical_union_of_disjoint_lower (oldLower i) (branchLower i) apart
      connected (oldCat i) cat

end
end D5.S3.Topology.StableCategory.RootConeColour
