/- GID: D5/S3/Topology/StableCategory/RelativeOriginalRigidity
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/RelativeOriginalRigidity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Original vertices outside a pinned set cannot move without domination. -/

import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Relation
import D5.S3.Topology.BarycentricBaseRigidity

/-!
# RelativeOriginalRigidity

Pinned original vertices and the incident-facet criterion propagate rigidity through a same-depth contiguity chain.
-/

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.RelativeOriginalRigidity

open BarycentricGraphDistance (Face Vertex)
open BarycentricNeighborhoodIteration (iteratedAmbient iteratedSubcomplex subdivision)
open BarycentricBaseRigidity
open Relation (ReflTransGen)
open private singleton_subdivision from D5.S3.Topology.BarycentricBaseRigidity

universe u

variable {V : Type u} {K A L : PreAbstractSimplicialComplex V}

noncomputable section

/-- Maps of the same subdivision depth that fix the specified original vertices. -/
def FixedOriginalMaps (hAK : A ≤ K) (r : ℕ) (pinned : Set (Vertex A)) :=
  {f : Vertex (baseAtDepth K A r) → Vertex (ambientAtDepth K r).2 //
    ∀ a ∈ pinned, f (baseVertexAtDepth hAK r a) =
      includeVertex (baseAtDepth_le hAK r) (baseVertexAtDepth hAK r a)}

/-- The same-depth inclusion as a map fixing the original vertices. -/
def fixedInclusion (hAK : A ≤ K) (r : ℕ) (pinned : Set (Vertex A)) :
    FixedOriginalMaps hAK r pinned :=
  ⟨includeVertex (baseAtDepth_le hAK r), fun _ _ => rfl⟩

/-- Every row of a chain from inclusion fixes all original base vertices if every
unpinned original vertex passes the incident-maximal-face test. The same statement
applied to a prefix gives the assertion for any intermediate row. -/
theorem relative_chain_fixes_original_vertices (hAK : A ≤ K) (r : ℕ)
    (pinned : Set (Vertex A)) (hcriterion : ∀ a ∉ pinned, MaximalFaceCriterionAt K a)
    {g : FixedOriginalMaps hAK r pinned}
    (hchain : ReflTransGen (fun f g => Contiguous f.val g.val)
      (fixedInclusion hAK r pinned) g) (a : Vertex A) :
    g.val (baseVertexAtDepth hAK r a) =
      includeVertex (baseAtDepth_le hAK r) (baseVertexAtDepth hAK r a) := by
  classical
  revert a
  induction hchain with
  | refl => intro a; rfl
  | @tail _ next _ hstep ih =>
    intro a
    by_cases ha : a ∈ pinned
    · exact next.property a ha
    · exact contiguous_preserves_original_vertex hAK r hstep ih a (hcriterion a ha)

/-- The original ambient vertices whose singletons belong to the retained complex. -/
def pinnedBy (K L : PreAbstractSimplicialComplex V) : Set (Vertex K) :=
  {a | ({a.val} : Finset V) ∈ L}

/-- Each unpinned vertex is the unique common vertex of its incident maximal faces. -/
def NoDominationOutside (K L : PreAbstractSimplicialComplex V) : Prop :=
  ∀ a : Vertex K, a ∉ pinnedBy K L → ∀ w : V,
    (∀ F : Face K, IsMax F → a.val ∈ F.val → w ∈ F.val) → w = a.val

private theorem maximal_face_criterion (h : NoDominationOutside K L)
    (a : Vertex K) (ha : a ∉ pinnedBy K L) : MaximalFaceCriterionAt K a := by
  letI : DecidableEq V := Classical.decEq V
  intro w hw
  apply h a ha w
  intro F hF hFa
  let G : Face K := ⟨insert w F.val, hw F hF hFa⟩
  have hFG : F ≤ G := by
    change F.val ⊆ insert w F.val
    exact Finset.subset_insert _ _
  have hwG : w ∈ G.val := by
    change w ∈ insert w F.val
    exact Finset.mem_insert_self _ _
  exact hF hFG hwG

private theorem retained_mem_iff {J P : PreAbstractSimplicialComplex V} (a : Vertex J)
    (n : ℕ) :
    ({(retainedVertex n a).val} : Finset (iteratedAmbient J n).1) ∈
        iteratedSubcomplex J P n ↔ ({a.val} : Finset V) ∈ P := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ({(subdividedVertex (retainedVertex n a)).val} : Finset _) ∈
        subdivision (iteratedAmbient J n).2 (iteratedSubcomplex J P n) ↔ _
    exact singleton_subdivision.trans ih

private theorem base_original_mem_iff (hAK : A ≤ K) (r : ℕ) (a : Vertex A) :
    ({(baseVertexAtDepth hAK r a).val} : Finset (ambientAtDepth K r).1) ∈
        baseAtDepth K L r ↔ ({a.val} : Finset V) ∈ L := by
  cases r with
  | zero => rfl
  | succ n =>
    exact (retained_mem_iff (P := subdivision K L) (subdividedVertex (includeVertex hAK a))
      n).trans singleton_subdivision

/-- No chain pinning the original vertices of the retained subcomplex can have
terminal image in its subdivision if an undominated outside vertex survives.
The terminal image condition is on vertices, which already suffices. -/
theorem no_relative_chain_into_of_no_domination
    (h : NoDominationOutside K L) (a : Vertex K) (ha : a ∉ pinnedBy K L) (r : ℕ)
    {g : FixedOriginalMaps (le_rfl : K ≤ K) r (pinnedBy K L)}
    (hchain : ReflTransGen (fun f g => Contiguous f.val g.val)
      (fixedInclusion (le_rfl : K ≤ K) r (pinnedBy K L)) g)
    (himage : ∀ x, ({(g.val x).val} : Finset (ambientAtDepth K r).1) ∈ baseAtDepth K L r) :
    False := by
  have hfix := relative_chain_fixes_original_vertices (le_rfl : K ≤ K) r (pinnedBy K L)
    (maximal_face_criterion h) hchain a
  have hmem := himage (baseVertexAtDepth (le_rfl : K ≤ K) r a)
  rw [hfix] at hmem
  exact ha ((base_original_mem_iff (L := L) (le_rfl : K ≤ K) r a).mp hmem)

/-- A same-depth contiguity chain of self-maps fixing the original vertices of L. -/
def FixedAmbientMaps (K L : PreAbstractSimplicialComplex V) (r : ℕ) :=
  {f : Vertex (ambientAtDepth K r).2 → Vertex (ambientAtDepth K r).2 //
    ∀ a ∈ pinnedBy K L,
      let x := includeVertex (baseAtDepth_le (le_rfl : K ≤ K) r)
        (baseVertexAtDepth (le_rfl : K ≤ K) r a)
      f x = x}

/-- The identity row for a relative contiguity chain of ambient self-maps. -/
def fixedIdentity (K L : PreAbstractSimplicialComplex V) (r : ℕ) :
    FixedAmbientMaps K L r :=
  ⟨id, fun _ _ => rfl⟩

/-- Ambient self-map formulation of the same obstruction. -/
theorem no_relative_self_chain_into_of_no_domination
    (h : NoDominationOutside K L) (a : Vertex K) (ha : a ∉ pinnedBy K L) (r : ℕ)
    {g : FixedAmbientMaps K L r}
    (hchain : ReflTransGen (fun f g => Contiguous f.val g.val) (fixedIdentity K L r) g)
    (himage : ∀ x, ({(g.val x).val} : Finset (ambientAtDepth K r).1) ∈ baseAtDepth K L r) :
    False := by
  let inc := includeVertex (baseAtDepth_le (le_rfl : K ≤ K) r)
  let restrict (f : FixedAmbientMaps K L r) :
      FixedOriginalMaps (le_rfl : K ≤ K) r (pinnedBy K L) :=
    ⟨f.val ∘ inc, f.property⟩
  have step (f g : FixedAmbientMaps K L r) (hfg : Contiguous f.val g.val) :
      Contiguous (restrict f).val (restrict g).val := by
    intro s hs
    exact hfg s (baseAtDepth_le (le_rfl : K ≤ K) r hs)
  exact no_relative_chain_into_of_no_domination h a ha r
    (ReflTransGen.lift restrict step _ _ hchain) (fun x => himage (inc x))

/-- A successful relative chain with an outside vertex supplies a candidate for
the first relative strong fold at depth zero. -/
theorem exists_dominated_vertex_of_relative_self_chain
    (a : Vertex K) (ha : a ∉ pinnedBy K L) (r : ℕ)
    {g : FixedAmbientMaps K L r}
    (hchain : ReflTransGen (fun f g => Contiguous f.val g.val) (fixedIdentity K L r) g)
    (himage : ∀ x, ({(g.val x).val} : Finset (ambientAtDepth K r).1) ∈ baseAtDepth K L r) :
    ∃ b : Vertex K, b ∉ pinnedBy K L ∧ ∃ w : V, w ≠ b.val ∧
      ∀ F : Face K, IsMax F → b.val ∈ F.val → w ∈ F.val := by
  classical
  by_contra hnone
  have h : NoDominationOutside K L := by
    intro b hb w hw
    by_contra hne
    exact hnone ⟨b, hb, w, hne, hw⟩
  exact no_relative_self_chain_into_of_no_domination h a ha r hchain himage

end

end D5.S3.Topology.StableCategory.RelativeOriginalRigidity

namespace D5.S3.Topology.StableCategory.FiveVertexRelativeObstruction

open BarycentricGraphDistance (Face Vertex)
open BarycentricNeighborhoodIteration (FullIn)
open BarycentricBaseRigidity (Contiguous ambientAtDepth baseAtDepth)
open RelativeOriginalRigidity
open Relation (ReflTransGen)

abbrev Label := Fin 5

private def generated (facets : Finset (Finset Label)) : PreAbstractSimplicialComplex Label where
  faces := {s | s.Nonempty ∧ ∃ t ∈ facets, s ⊆ t}
  isRelLowerSet_faces := by
    intro s hs
    obtain ⟨hne, t, ht, hst⟩ := hs
    exact ⟨hne, fun u hus hu => ⟨hu, t, ht, hus.trans hst⟩⟩

private instance (facets : Finset (Finset Label)) (s : Finset Label) :
    Decidable (s ∈ generated facets) :=
  inferInstanceAs (Decidable (s.Nonempty ∧ ∃ t ∈ facets, s ⊆ t))

/-- The facets in disk shelling order. -/
def triangle (i : Fin 5) : Finset Label :=
  ![{0, 1, 2}, {0, 1, 3}, {1, 2, 4}, {1, 3, 4}, {0, 2, 3}] i

def facets : Finset (Finset Label) := Finset.univ.image triangle

abbrev disk := generated facets
abbrev retainedFacet := generated {triangle 2}

theorem retained_facet_full : FullIn retainedFacet disk := by
  constructor
  · intro s hs
    obtain ⟨hne, t, ht, hst⟩ := hs
    obtain rfl := Finset.mem_singleton.mp ht
    exact ⟨hne, triangle 2, Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩, hst⟩
  · intro F h
    refine ⟨(disk.isRelLowerSet_faces F.property).1, triangle 2,
      Finset.mem_singleton_self _, ?_⟩
    intro v hv
    obtain ⟨_, t, ht, hvt⟩ := h v hv
    obtain rfl := Finset.mem_singleton.mp ht
    exact hvt (Finset.mem_singleton_self _)

private theorem facets_max_table :
    ∀ t ∈ facets, ∀ u ∈ facets, t ⊆ u → u ⊆ t := by decide +kernel

private theorem facets_mem_table : ∀ t ∈ facets, t ∈ disk := by decide +kernel

private theorem facet_is_max (t : Finset Label) (ht : t ∈ facets) :
    IsMax (⟨t, facets_mem_table t ht⟩ : Face disk) := by
  intro F hF
  change t ⊆ F.val at hF
  change F.val ⊆ t
  obtain ⟨_, u, hu, hFu⟩ := F.property
  exact hFu.trans (facets_max_table t ht u hu (hF.trans hFu))

private theorem no_domination_table :
    ∀ a w : Label, ¬ ({a} : Finset Label) ∈ retainedFacet →
      (∀ t ∈ facets, a ∈ t → w ∈ t) → w = a := by decide +kernel

theorem no_domination_outside_retained_facet : NoDominationOutside disk retainedFacet := by
  intro a ha w hw
  exact no_domination_table a.val w ha (fun t ht hat =>
    hw ⟨t, facets_mem_table t ht⟩ (facet_is_max t ht) hat)

private def outsideVertex : Vertex disk := ⟨0, by decide +kernel⟩

private theorem outside_vertex_unpinned : outsideVertex ∉ pinnedBy disk retainedFacet := by
  change ¬ ({0} : Finset Label) ∈ retainedFacet
  decide +kernel

/-- At every ordinary depth, a self-map chain from the identity that fixes the
original vertices 1, 2 and 4 cannot terminate in the subdivided facet 124. -/
theorem no_fold_onto_facet_124 (r : ℕ)
    {g : FixedAmbientMaps disk retainedFacet r}
    (hchain : ReflTransGen (fun f g => Contiguous f.val g.val)
      (fixedIdentity disk retainedFacet r) g)
    (himage : ∀ x, ({(g.val x).val} : Finset (ambientAtDepth disk r).1) ∈
      baseAtDepth disk retainedFacet r) :
    False :=
  no_relative_self_chain_into_of_no_domination no_domination_outside_retained_facet
    outsideVertex outside_vertex_unpinned r hchain himage

private def earlierFacets (i : Fin 5) : Finset (Finset Label) :=
  (Finset.univ.filter fun j : Fin 5 => j < i).image triangle

/-- The edges generating the intersection with earlier triangles. -/
def attachingEdges (i : Fin 5) : Finset (Finset Label) :=
  ![∅, {{0, 1}}, {{1, 2}}, {{1, 3}, {1, 4}}, {{0, 2}, {0, 3}}] i

/-- Finite certificates for the shelling intersections and their boundary incidence. -/
theorem shelling_data :
    (∀ i : Fin 5, ∀ s ∈ (Finset.univ : Finset Label).powerset,
      (s ∈ generated (earlierFacets i) ∧ s ∈ generated {triangle i}) ↔
        s ∈ generated (attachingEdges i)) ∧
    (∀ i : Fin 5, ∀ e ∈ attachingEdges i,
      ((earlierFacets i).filter fun t => e ⊆ t).card = 1) := by
  decide +kernel

end D5.S3.Topology.StableCategory.FiveVertexRelativeObstruction
