/- GID: D5/S3/Topology/StableCategory/CappedCycleSharedMarks
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/CappedCycleSharedMarks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Categorical partitions extend across compatible shared caps of capped cycles, including every tetrahedral gate. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Topology.StableCategory.CappedConicalTrace
import D5.S3.Topology.StableCategory.CappedCycleTree

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.CappedCycleSharedMarks

open BarycentricGraphDistance (Face)
open ConnectedCategoryGraft (Categorical)
open DynamicConeTrace (extendedBlue trace)
open FacetClusterFold (facesIn)
open MixedSimplexChart (simplex)
open Relation (EqvGen)
open CappedCycleSupport CappedCycleGeometry

open private bridge_of_tetrahedron map_face map_mono mem_mapped singleton_core_mapped
  singleton_of_mem singleton_preimage simplex_le_of_face from
  D5.S3.Topology.StableCategory.CappedCycleTree

variable {V : Type} [DecidableEq V] {n : ℕ}

/-- The cycle core together with the whole simplex on each cap whose tip edge
is supported on the overlap. -/
def sharedCore (h3 : 3 ∣ n) (S : Finset (Vertex n)) :
    PreAbstractSimplicialComplex (Vertex n) where
  faces := {s | s ∈ cycleCore n ∨
    ∃ i : ZMod n, tipEdge i ⊆ S ∧ s ∈ simplex (capFacet h3 i)}
  isRelLowerSet_faces := by
    rintro s (hs | ⟨i, hi, hs⟩)
    · obtain ⟨hne, hdown⟩ := (cycleCore n).isRelLowerSet_faces hs
      exact ⟨hne, fun _ hsub ht => Or.inl (hdown hsub ht)⟩
    · obtain ⟨hne, hdown⟩ := (simplex (capFacet h3 i)).isRelLowerSet_faces hs
      exact ⟨hne, fun _ hsub ht => Or.inr ⟨i, hi, hdown hsub ht⟩⟩

/-- The old complex contains the restriction of the enlarged core to the overlap. -/
def Seam (h3 : 3 ∣ n) (S : Finset (Vertex n)) (e : Vertex n ↪ V)
    (R : PreAbstractSimplicialComplex V) : Prop :=
  ∀ s ∈ sharedCore h3 S, s ⊆ S → s.map e ∈ R

private theorem sharedCore_le_capped {h3 : 3 ∣ n} {S : Finset (Vertex n)} :
    sharedCore h3 S ≤ cappedCycle h3 := by
  rintro s (hs | ⟨i, _, hs⟩)
  · exact cycleCore_le_capped hs
  · exact simplex_le_of_face (capFacet_mem h3 i) hs

private theorem insert_mem_sharedCore {h3 : 3 ∣ n} {S : Finset (Vertex n)}
    {b : Vertex n} (hbCentre : b ∈ centres n)
    (centreInCaps : ∀ i : ZMod n, tipEdge i ⊆ S → b ∈ capFacet h3 i)
    {s : Finset (Vertex n)} (hs : s ∈ sharedCore h3 S) :
    insert b s ∈ sharedCore h3 S := by
  rcases hs with hs | ⟨i, hi, hs⟩
  · exact Or.inl (insert_centre_mem_core hbCentre hs)
  · exact Or.inr ⟨i, hi, Finset.insert_nonempty _ _,
      Finset.insert_subset_iff.mpr ⟨centreInCaps i hi, hs.2⟩⟩

private theorem mem_sharedCore_of_subset {h3 : 3 ∣ n} {S s : Finset (Vertex n)}
    (hs : s ∈ cappedCycle h3) (hsub : s ⊆ S) : s ∈ sharedCore h3 S := by
  by_cases hcore : s ∈ cycleCore n
  · exact Or.inl hcore
  · obtain ⟨i, hi, hcap⟩ := outside_core_has_tipEdge hs hcore
    exact Or.inr ⟨i, hi.trans hsub, ((cappedCycle h3).isRelLowerSet_faces hs).1, hcap⟩

/-- Extend the relative categorical partition across a conical overlap that
can contain cap marks. The enlarged core contains those caps, and both old
colour classes are preserved exactly. -/
theorem extend_over_capped_cycle
    {h3 : 3 ∣ n} (hn : 6 ≤ n) (e : Vertex n ↪ V)
    {A R : PreAbstractSimplicialComplex V}
    (hRA : R ≤ A) (hBA : (cappedCycle h3).map e ≤ A)
    (S : Finset (Vertex n)) (b : Vertex n) (hb : b ∈ S) (hbCentre : b ∈ centres n)
    (centreInCaps : ∀ i : ZMod n, tipEdge i ⊆ S → b ∈ capFacet h3 i)
    (fresh : ∀ x : Vertex n, ({e x} : Finset V) ∈ R → x ∈ S)
    (seam : Seam h3 S e R)
    (connected : ∀ s t : Face A, EqvGen (· ≤ ·) s t)
    (oldBlue : Set (Face A)) (oldLower : IsLowerSet oldBlue)
    (oldIn : oldBlue ⊆ facesIn A R) (oldCat : Categorical oldBlue)
    (oldRed : Categorical (facesIn A R \ oldBlue))
    (singleBlue : ∀ s : Face A, s.val ∈ R → s.val.card = 1 → s ∈ oldBlue) :
    let B := (cappedCycle h3).map e
    let Blue := extendedBlue R ((sharedCore h3 S).map e) (S.map e) (e b) oldBlue
    let Red := facesIn A (R ⊔ B) \ Blue
    IsLowerSet Blue ∧ Blue ⊆ facesIn A (R ⊔ B) ∧ Categorical Blue ∧ Categorical Red ∧
      Blue ∩ facesIn A R = oldBlue ∧ Red ∩ facesIn A R = facesIn A R \ oldBlue ∧
      (∀ s : Face A, s.val ∈ R ⊔ B → s.val.card = 1 → s ∈ Blue) := by
  classical
  let : NeZero n := ⟨by omega⟩
  let B := (cappedCycle h3).map e
  let Core := (sharedCore h3 S).map e
  have shared (v : V) (hvR : ({v} : Finset V) ∈ R) (hvB : ({v} : Finset V) ∈ B) :
      v ∈ S.map e := by
    obtain ⟨t, _, he⟩ := mem_mapped.mp hvB
    obtain ⟨x, _, rfl⟩ := singleton_preimage he
    exact Finset.mem_map_of_mem e (fresh x hvR)
  have cone : ∀ s ∈ Core, insert (e b) s ∈ Core := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := mem_mapped.mp hs
    rw [← Finset.map_insert]
    exact map_face e (insert_mem_sharedCore hbCentre centreInCaps ht)
  have traceOld : ∀ s ∈ B, trace (S.map e) (e b) s ∈ R := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := mem_mapped.mp hs
    have augCore : insert b (t ∩ S) ∈ sharedCore h3 S := by
      by_cases hne : (t ∩ S).Nonempty
      · have cutIn : t ∩ S ∈ cappedCycle h3 :=
          ((cappedCycle h3).isRelLowerSet_faces ht).2 Finset.inter_subset_left hne
        exact insert_mem_sharedCore hbCentre centreInCaps
          (mem_sharedCore_of_subset cutIn Finset.inter_subset_right)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.insert_empty]
        exact Or.inl (singleton_mem_core b)
    rw [trace, ← Finset.map_inter, ← Finset.map_insert]
    exact seam _ augCore (Finset.insert_subset_iff.mpr ⟨hb, Finset.inter_subset_right⟩)
  have singletonCore (v : V) (hv : ({v} : Finset V) ∈ B) :
      ({v} : Finset V) ∈ Core := by
    have hcore : cycleCore n ≤ sharedCore h3 S := fun _ hs => Or.inl hs
    exact map_mono e hcore (singleton_core_mapped e v hv)

  let Active := {i : ZMod n // ¬ tipEdge i ⊆ S}
  let mark (i : Active) : Face A :=
    ⟨(tipEdge i.val).map e, hBA (map_face e (tipEdge_mem h3 i.val))⟩
  have capIn (i : Active) : (capFacet h3 i.val).map e ∈ B :=
    map_face e (capFacet_mem h3 i.val)
  let cap (i : Active) : Face A := ⟨(capFacet h3 i.val).map e, hBA (capIn i)⟩
  have privateMark (i : Active) : (mark i).val ∉ R := by
    intro hi
    apply i.property
    intro x hx
    exact fresh x (singleton_of_mem hi (Finset.mem_map_of_mem e hx))
  have markBelow (i : Active) : mark i ≤ cap i :=
    Finset.map_subset_map.mpr (tipEdge_subset_cap h3 i.val)
  have bounded (i : Active) {s : Face A} (hs : s.val ∈ B) (hm : mark i ≤ s) :
      s ≤ cap i := by
    obtain ⟨t, ht, he⟩ := mem_mapped.mp hs
    change (tipEdge i.val).map e ⊆ s.val at hm
    change s.val ⊆ (capFacet h3 i.val).map e
    rw [← he] at hm ⊢
    exact Finset.map_subset_map.mpr
      (subset_cap_of_tipEdge hn ht (Finset.map_subset_map.mp hm))
  have distinct (i j : Active) (h : mark i ≤ cap j) : i = j := by
    apply Subtype.ext
    exact cap_tip_index_unique hn (Finset.map_subset_map.mp h)
  have outsideCore {s : Face A} (hs : s.val ∈ B) (hc : s.val ∉ Core) :
      ∃ i, mark i ≤ s := by
    obtain ⟨t, ht, he⟩ := mem_mapped.mp hs
    have htShared : t ∉ sharedCore h3 S := fun h => hc (he ▸ map_face e h)
    obtain ⟨i, hi, htCap⟩ := outside_core_has_tipEdge ht (fun h => htShared (Or.inl h))
    have hiActive : ¬ tipEdge i ⊆ S := by
      intro hiS
      exact htShared (Or.inr ⟨i, hiS, ((cappedCycle h3).isRelLowerSet_faces ht).1, htCap⟩)
    refine ⟨⟨i, hiActive⟩, ?_⟩
    change (tipEdge i).map e ⊆ s.val
    rw [← he]
    exact Finset.map_subset_map.mpr hi
  exact CappedConicalTrace.extends_categorical_partition (I := Active) (B := B) (C := Core)
    hRA hBA (map_mono e sharedCore_le_capped) (S.map e) (e b)
    (Finset.mem_map_of_mem e hb) shared cone traceOld singletonCore
    mark cap capIn privateMark markBelow bounded distinct outsideCore (fun i => connected (cap i))
    oldBlue oldLower oldIn oldCat oldRed singleBlue

/-- Every tetrahedral gate gives a shared-core extension with both exact old
colour restrictions. -/
theorem extend_over_tetrahedral_gate
    {h3 : 3 ∣ n} (hn : 6 ≤ n) (e : Vertex n ↪ V)
    {A R : PreAbstractSimplicialComplex V}
    (hRA : R ≤ A) (hBA : (cappedCycle h3).map e ≤ A)
    (S : Finset (Vertex n)) (hS : S ∈ cappedCycle h3) (hCard : S.card = 4)
    (hOld : S.map e ∈ R)
    (fresh : ∀ x : Vertex n, ({e x} : Finset V) ∈ R → x ∈ S)
    (connected : ∀ s t : Face A, EqvGen (· ≤ ·) s t)
    (oldBlue : Set (Face A)) (oldLower : IsLowerSet oldBlue)
    (oldIn : oldBlue ⊆ facesIn A R) (oldCat : Categorical oldBlue)
    (oldRed : Categorical (facesIn A R \ oldBlue))
    (singleBlue : ∀ s : Face A, s.val ∈ R → s.val.card = 1 → s ∈ oldBlue) :
    ∃ b ∈ S, b ∈ centres n ∧
      let B := (cappedCycle h3).map e
      let Blue := extendedBlue R ((sharedCore h3 S).map e) (S.map e) (e b) oldBlue
      let Red := facesIn A (R ⊔ B) \ Blue
      IsLowerSet Blue ∧ Blue ⊆ facesIn A (R ⊔ B) ∧ Categorical Blue ∧ Categorical Red ∧
        Blue ∩ facesIn A R = oldBlue ∧ Red ∩ facesIn A R = facesIn A R \ oldBlue ∧
        (∀ s : Face A, s.val ∈ R ⊔ B → s.val.card = 1 → s ∈ Blue) := by
  obtain ⟨_, b, _, hb, hbCentre, _⟩ := bridge_of_tetrahedron hn hS hCard
  have centreInCaps (i : ZMod n) (hi : tipEdge i ⊆ S) : b ∈ capFacet h3 i :=
    subset_cap_of_tipEdge hn hS hi hb
  have seam : Seam h3 S e R := by
    intro s hs hsub
    have hMap : s.map e ∈ (sharedCore h3 S).map e := map_face e hs
    have hne := ((sharedCore h3 S).map e).isRelLowerSet_faces hMap
    exact (R.isRelLowerSet_faces hOld).2 (Finset.map_subset_map.mpr hsub) hne.1
  exact ⟨b, hb, hbCentre, extend_over_capped_cycle hn e hRA hBA S b hb hbCentre
    centreInCaps fresh seam connected oldBlue oldLower oldIn oldCat oldRed singleBlue⟩

end D5.S3.Topology.StableCategory.CappedCycleSharedMarks
