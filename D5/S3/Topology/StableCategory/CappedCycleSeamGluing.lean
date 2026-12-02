/- GID: D5/S3/Topology/StableCategory/CappedCycleSeamGluing
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/CappedCycleSeamGluing
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.Convex.Contractible]
   utility: none
   digest: A positive finite succession of capped cycles attached along compatible conical seams has weak category one and stable category two. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Geometry.RelativeCollapse.CappedConicalCollapse
import D5.S3.Topology.StableCategory.CappedCycleSharedMarks
import D5.S3.Topology.StableCategory.CappedCycleTreeCollapse

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.CappedCycleSeamGluing

open D5.S3.Geometry
open FiniteRelativeSimplicialCollapse (Sequence)
open FiniteConeCollapse (faceSimplex faceSimplex_eq_convexHull realization realization_mem_iff)
open FiniteSimplicialJoin (Space)
open BarycentricBaseRigidity (sd)
open BarycentricGraphDistance (Face)
open CappedCycleSupport CappedCycleGeometry
open CappedCycleSharedMarks (Seam sharedCore)
open ConnectedCategoryGraft (Categorical HasCategoricalCover)
open FacetClusterFold (facesIn)
open MixedSimplexChart (simplex)
open OrdinarySubdivisionTransfer (finiteSpaceSubdivision)
open PartialOrder (NonemptyFiniteChains)
open Relation (EqvGen)

open private card_core card_cap core_cone_mapped linked_of_singleton_cone map_face map_mono
  mapped_cappedCycle_rigid mem_mapped singleton_core_mapped singleton_of_mem singleton_preimage
  from D5.S3.Topology.StableCategory.CappedCycleTree
open private sharedCore_le_capped insert_mem_sharedCore mem_sharedCore_of_subset
  from D5.S3.Topology.StableCategory.CappedCycleSharedMarks
open private capPivot capPivot_mem capPivot_notMem_tipEdge tipEdge_notMem_core
  from D5.S3.Topology.StableCategory.CappedCycleTreeCollapse
open private faceSimplex_mono from D5.S3.Geometry.FiniteConeCollapse

variable {V : Type} [DecidableEq V] {n : ℕ}

private theorem seam_apex_mem {h3 : 3 ∣ n} {S : Finset (Vertex n)} {e : Vertex n ↪ V}
    {R : PreAbstractSimplicialComplex V} {b : Vertex n} (hb : b ∈ S)
    (seam : Seam h3 S e R) : ({e b} : Finset V) ∈ R := by
  simpa only [Finset.map_singleton] using
    seam {b} (Or.inl (singleton_mem_core b)) (Finset.singleton_subset_iff.mpr hb)

/-- A capped cycle collapses relative to any compatible conical seam, including
one containing tip marks. -/
theorem exists_attachment_collapse [Fintype V] {h3 : 3 ∣ n} (hn : 6 ≤ n)
    (e : Vertex n ↪ V) {R : PreAbstractSimplicialComplex V}
    (S : Finset (Vertex n)) (b : Vertex n) (hb : b ∈ S) (hbCentre : b ∈ centres n)
    (centreInCaps : ∀ i : ZMod n, tipEdge i ⊆ S → b ∈ capFacet h3 i)
    (fresh : ∀ x : Vertex n, ({e x} : Finset V) ∈ R → x ∈ S)
    (seam : Seam h3 S e R) :
    Nonempty (Sequence (R ⊔ (cappedCycle h3).map e) R) := by
  classical
  let : NeZero n := ⟨by omega⟩
  let B := (cappedCycle h3).map e
  let C := (sharedCore h3 S).map e
  let Active := {i : ZMod n // ¬ tipEdge i ⊆ S}
  let mark (i : Active) := (tipEdge i.val).map e
  let cap (i : Active) := (capFacet h3 i.val).map e
  have oldSupport {s : Finset (Vertex n)} (hs : s.map e ∈ R) : s ⊆ S :=
    fun x hx => fresh x (singleton_of_mem hs (Finset.mem_map_of_mem e hx))
  have shared (v : V) (hvR : ({v} : Finset V) ∈ R) (hvB : ({v} : Finset V) ∈ B) :
      v ∈ S.map e := by
    obtain ⟨t, _, he⟩ := mem_mapped.mp hvB
    obtain ⟨x, _, rfl⟩ := singleton_preimage he
    exact Finset.mem_map_of_mem e (fresh x hvR)
  have cone (s : Finset V) (hs : s ∈ C) : insert (e b) s ∈ C := by
    obtain ⟨t, ht, rfl⟩ := mem_mapped.mp hs
    rw [← Finset.map_insert]
    exact map_face e (insert_mem_sharedCore hbCentre centreInCaps ht)
  have traceOld (s : Finset V) (hs : s ∈ B) : insert (e b) (s ∩ S.map e) ∈ R := by
    obtain ⟨t, ht, rfl⟩ := mem_mapped.mp hs
    have traceCore : insert b (t ∩ S) ∈ sharedCore h3 S := by
      by_cases hne : (t ∩ S).Nonempty
      · have cutIn : t ∩ S ∈ cappedCycle h3 :=
          ((cappedCycle h3).isRelLowerSet_faces ht).2 Finset.inter_subset_left hne
        exact insert_mem_sharedCore hbCentre centreInCaps
          (mem_sharedCore_of_subset cutIn Finset.inter_subset_right)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.insert_empty]
        exact Or.inl (singleton_mem_core b)
    rw [← Finset.map_inter, ← Finset.map_insert]
    exact seam _ traceCore (Finset.insert_subset_iff.mpr ⟨hb, Finset.inter_subset_right⟩)
  have markOutside (i : Active) : mark i ∉ R ⊔ C := by
    rintro (hold | hcore)
    · exact i.property (oldSupport hold)
    · obtain ⟨t, ht, he⟩ := mem_mapped.mp hcore
      change t.map e = (tipEdge i.val).map e at he
      have ht' := Finset.map_injective e he ▸ ht
      rcases ht' with ht' | ⟨j, hj, hcap⟩
      · exact tipEdge_notMem_core (h3 := h3) hn i.val ht'
      · exact i.property ((cap_tip_index_unique hn hcap.2).symm ▸ hj)
  have outsideCore {s : Finset V} (hs : s ∈ B) (hout : s ∉ C) : ∃ i, mark i ⊆ s := by
    obtain ⟨t, ht, rfl⟩ := mem_mapped.mp hs
    obtain ⟨i, hi, hcap⟩ := outside_core_has_tipEdge ht
      (fun hc => hout (map_face e (Or.inl hc)))
    have privateTip : ¬ tipEdge i ⊆ S := fun hiS =>
      hout (map_face e (Or.inr ⟨i, hiS, ((cappedCycle h3).isRelLowerSet_faces ht).1, hcap⟩))
    exact ⟨⟨i, privateTip⟩, Finset.map_subset_map.mpr hi⟩
  have bounded (i : Active) {s : Finset V} (hs : s ∈ B) (hm : mark i ⊆ s) : s ⊆ cap i := by
    obtain ⟨t, ht, rfl⟩ := mem_mapped.mp hs
    exact Finset.map_subset_map.mpr (subset_cap_of_tipEdge hn ht (Finset.map_subset_map.mp hm))
  exact CappedConicalCollapse.exists_sequence (map_mono e sharedCore_le_capped)
    (S.map e) (e b) (Finset.mem_map_of_mem e hb) shared cone traceOld mark cap
    (fun i => e (capPivot h3 i.val)) (fun i => map_face e (tipEdge_mem h3 i.val)) markOutside
    (fun i => map_face e (capFacet_mem h3 i.val)) outsideCore bounded
    (fun _ _ h => Subtype.ext (cap_tip_index_unique hn (Finset.map_subset_map.mp h)))
    (fun i => ⟨Finset.mem_map_of_mem e (capPivot_mem h3 i.val),
      fun h => capPivot_notMem_tipEdge h3 i.val ((Finset.mem_map' e).mp h)⟩)

/-- A finite succession of compatible capped-cycle attachments to a singleton.
The index counts the attachments. -/
inductive Gluing : ℕ → PreAbstractSimplicialComplex V → Prop
  | start (v : V) : Gluing 0 (simplex {v})
  | attach {m : ℕ} {R : PreAbstractSimplicialComplex V} (old : Gluing m R)
      (n : ℕ) (h3 : 3 ∣ n) (hn : 6 ≤ n) (e : Vertex n ↪ V)
      (S : Finset (Vertex n)) (b : Vertex n) (hb : b ∈ S) (hbCentre : b ∈ centres n)
      (centreInCaps : ∀ i : ZMod n, tipEdge i ⊆ S → b ∈ capFacet h3 i)
      (fresh : ∀ x : Vertex n, ({e x} : Finset V) ∈ R → x ∈ S)
      (seam : Seam h3 S e R) :
      Gluing (m + 1) (R ⊔ (cappedCycle h3).map e)

variable {m : ℕ} {K : PreAbstractSimplicialComplex V}

private theorem singleton_in_simplex (v : V) : ({v} : Finset V) ∈ simplex {v} :=
  ⟨Finset.singleton_nonempty _, Finset.Subset.refl _⟩

/-- Every sequence collapses onto its initial singleton. -/
theorem exists_gluing_collapse [Fintype V] (built : Gluing m K) :
    ∃ v : V, Nonempty (Sequence K (simplex {v})) := by
  induction built with
  | start v => exact ⟨v, ⟨.refl _⟩⟩
  | attach _ _ _ hn e S b hb hbCentre centreInCaps fresh seam ih =>
    obtain ⟨v, ⟨oldCollapse⟩⟩ := ih
    obtain ⟨newCollapse⟩ := exists_attachment_collapse hn e S b hb hbCentre centreInCaps fresh seam
    exact ⟨v, ⟨newCollapse.append oldCollapse⟩⟩

private theorem linked_of_gluing (built : Gluing m K) :
    ∀ {A : PreAbstractSimplicialComplex V}, K ≤ A →
      ∀ s t : Face A, s.val ∈ K → t.val ∈ K → EqvGen (· ≤ ·) s t := by
  induction built with
  | start v =>
    intro A hA s t hs ht
    let p : Face A := ⟨{v}, hA (singleton_in_simplex v)⟩
    exact .trans _ p _ (.rel _ _ hs.2) (.symm _ _ (.rel _ _ ht.2))
  | @attach _ R _ n h3 _ e _ b hb hbCentre _ _ seam ih =>
    intro A hA s t hs ht
    let B := (cappedCycle h3).map e
    have hRA : R ≤ A := le_sup_left.trans hA
    have hBA : B ≤ A := le_sup_right.trans hA
    have hbR := seam_apex_mem hb seam
    let p : Face A := ⟨{e b}, hRA hbR⟩
    have edge (x : V) (hx : ({x} : Finset V) ∈ B) : ({e b, x} : Finset V) ∈ A :=
      hBA (map_mono e cycleCore_le_capped (core_cone_mapped e hbCentre _
        (singleton_core_mapped e x hx)))
    have path (z : Face A) (hz : z.val ∈ R ⊔ B) : EqvGen (· ≤ ·) z p :=
      hz.elim (fun h => ih hRA z p h hbR)
        (linked_of_singleton_cone hBA (e b) p.property edge z)
    exact .trans _ p _ (path s hs) (.symm _ _ (path t ht))

private theorem partition_of_gluing {A : PreAbstractSimplicialComplex V}
    (built : Gluing m K) (hKA : K ≤ A)
    (connected : ∀ s t : Face A, EqvGen (· ≤ ·) s t) :
    ∃ Blue : Set (Face A), IsLowerSet Blue ∧ Blue ⊆ facesIn A K ∧
      Categorical Blue ∧ Categorical (facesIn A K \ Blue) ∧
      (∀ s : Face A, s.val ∈ K → s.val.card = 1 → s ∈ Blue) := by
  induction built with
  | start v =>
    let Blue := facesIn A (simplex {v})
    let p : Face A := ⟨{v}, hKA (singleton_in_simplex v)⟩
    refine ⟨Blue, ?_, (fun _ h => h), ⟨p, .rel _ _ (fun s => s.property.2)⟩,
      ⟨p, .rel _ _ (fun s => (s.property.2 s.property.1).elim)⟩, fun _ hs _ => hs⟩
    intro a b hba ha
    exact ((simplex {v}).isRelLowerSet_faces ha).2 hba (A.isRelLowerSet_faces b.property).1
  | @attach _ R _ n h3 hn e S b hb hbCentre centreInCaps fresh seam ih =>
    have hRA : R ≤ A := le_sup_left.trans hKA
    have hBA : (cappedCycle h3).map e ≤ A := le_sup_right.trans hKA
    obtain ⟨Blue, lower, hIn, blueCat, redCat, single⟩ := ih hRA
    obtain ⟨lower', hIn', blueCat', redCat', _, _, single'⟩ :=
      CappedCycleSharedMarks.extend_over_capped_cycle hn e hRA hBA S b hb hbCentre
        centreInCaps fresh seam connected Blue lower hIn blueCat redCat single
    exact ⟨_, lower', hIn', blueCat', redCat', single'⟩

private theorem gluing_rank (built : Gluing m K) : ∀ F ∈ K, F.card ≤ 5 := by
  induction built with
  | start v =>
    intro F hF
    exact (Finset.card_le_card hF.2).trans (by simp)
  | @attach _ R _ n h3 hn e _ _ _ _ _ _ _ ih =>
    intro F hF
    rcases hF with hF | hF
    · exact ih F hF
    · let : NeZero n := ⟨by omega⟩
      obtain ⟨G, ⟨_, i, hcore | hcap⟩, rfl⟩ := mem_mapped.mp hF
      · exact (Finset.card_map e (s := G)).trans_le
          ((Finset.card_le_card hcore).trans (by rw [card_core hn i]))
      · exact (Finset.card_map e (s := G)).trans_le
          ((Finset.card_le_card hcap).trans (by rw [card_cap hn i]))

variable [Finite V]

/-- The upper bound is attained at the second ordinary subdivision. -/
theorem two_cover_of_gluing (built : Gluing m K) :
    HasCategoricalCover (NonemptyFiniteChains (NonemptyFiniteChains (Face K))) 2 := by
  classical
  let : Finite (Face K) := Finite.of_injective Subtype.val Subtype.val_injective
  have connected (s t : Face K) : EqvGen (· ≤ ·) s t :=
    linked_of_gluing built le_rfl s t s.property t.property
  obtain ⟨Blue, _, _, catBlue, catRed, _⟩ := partition_of_gluing built le_rfl connected
  apply SubdivisionCategoricalCover.hasCategoricalCover_double_subdivision catBlue catRed
  intro s
  by_cases hs : s ∈ Blue
  · exact Or.inl hs
  · exact Or.inr ⟨s.property, hs⟩

/-- The realization of the face order complex is contractible. -/
theorem contractible_face_order_complex (built : Gluing m K) :
    ContractibleSpace (Space (sd K)) := by
  let : Fintype V := Fintype.ofFinite V
  obtain ⟨v, ⟨collapse⟩⟩ := exists_gluing_collapse built
  have heq : realization (simplex ({v} : Finset V)) = faceSimplex {v} := by
    ext x
    rw [realization_mem_iff]
    exact ⟨fun ⟨_, ht, hx⟩ => faceSimplex_mono ht.2 hx,
      fun hx => ⟨{v}, singleton_in_simplex v, hx⟩⟩
  have : ContractibleSpace (Space (simplex ({v} : Finset V))) := by
    change ContractibleSpace ↥(realization (simplex ({v} : Finset V)))
    rw [heq, faceSimplex_eq_convexHull, Finset.coe_singleton, Set.image_singleton,
      convexHull_singleton]
    infer_instance
  let : ContractibleSpace (Space K) := collapse.collapseEquiv.contractibleSpace
  exact (BarycentricRealization.realizationHomeomorph K).contractibleSpace

private theorem lower_of_block {h3 : 3 ∣ n} (hn : 6 ≤ n) (e : Vertex n ↪ V)
    (block : (cappedCycle h3).map e ≤ K) (rank : ∀ F ∈ K, F.card ≤ 5)
    (r k : ℕ) (cover : @HasCategoricalCover (finiteSpaceSubdivision (Face K) r).1
      (finiteSpaceSubdivision (Face K) r).2 k) : 2 ≤ k := by
  let A := (cappedCycle h3).map e
  let a₀ : Vertex n := Sum.inl 0
  let a₁ : Vertex n := Sum.inl 1
  have inBlock (x : Vertex n) : ({e x} : Finset V) ∈ A := by
    simpa only [Finset.map_singleton] using
      map_face e (cycleCore_le_capped (singleton_mem_core x))
  let a : BarycentricGraphDistance.Vertex A := ⟨e a₀, inBlock a₀⟩
  let b : BarycentricGraphDistance.Vertex A := ⟨e a₁, inBlock a₁⟩
  have hne : a ≠ b := by
    intro h
    have he : e a₀ = e a₁ := congrArg Subtype.val h
    exact (by decide : (0 : ZMod 3) ≠ 1) (Sum.inl.inj (e.injective he))
  exact StableRigidLower.cover_lower_of_rigid_subcomplex block
    (mapped_cappedCycle_rigid hn e block rank) hne r k cover

/-- Any positive succession of compatible conical attachments has weak
category one and exact stable category two. -/
theorem weak_category_one_and_stable_category_two (built : Gluing (m + 1) K) :
    ContractibleSpace (Space (sd K)) ∧
      IsLeast {k : ℕ | ∃ r : ℕ, @HasCategoricalCover (finiteSpaceSubdivision (Face K) r).1
        (finiteSpaceSubdivision (Face K) r).2 k} 2 := by
  refine ⟨contractible_face_order_complex built, ⟨⟨2, two_cover_of_gluing built⟩, ?_⟩⟩
  rintro k ⟨r, cover⟩
  have rank := gluing_rank built
  cases built with
  | attach _ _ _ hn e _ _ _ _ _ _ _ =>
    exact lower_of_block hn e le_sup_right rank r k cover

end D5.S3.Topology.StableCategory.CappedCycleSeamGluing
