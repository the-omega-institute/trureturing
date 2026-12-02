/- GID: D5/S3/Topology/StableCategory/CappedCycleTreeCollapse
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/CappedCycleTreeCollapse
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.Convex.Contractible]
   utility: none
   digest: Capped-cycle gluings collapse onto the initial tetrahedron and have contractible face order complexes, with stable category two when an embedded block is present. -/

import D5.S3.Geometry.RelativeCollapse.RelativeExteriorCollapse
import D5.S3.Topology.BarycentricRealization
import D5.S3.Topology.StableCategory.CappedCycleTree
import Mathlib.Analysis.Convex.Contractible

/-! Relative elementary collapses and contractible realizations for capped-cycle gluings. -/

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.CappedCycleTreeCollapse

open D5.S3.Geometry
open FiniteRelativeSimplicialCollapse (Sequence)
open FiniteConeCollapse (faceSimplex faceSimplex_eq_convexHull realization realization_mem_iff)
open FiniteSimplicialJoin (Space)
open BarycentricBaseRigidity (sd)
open BarycentricGraphDistance (Face)
open ConnectedCategoryGraft (HasCategoricalCover)
open OrdinarySubdivisionTransfer (finiteSpaceSubdivision)
open MixedSimplexChart (simplex)
open CappedCycleSupport CappedCycleGeometry
open ExactCappedCycleExtension (CappedCycleGluing stable_category_two_of_capped_cycle_gluing)

open private mem_centres mem_capFacet from
  D5.S3.Topology.StableCategory.CappedCycleSupport
open private bridge_of_tetrahedron card_cap core_cone_mapped map_face map_mono mem_mapped
  simplex_le_of_face singleton_of_mem from D5.S3.Topology.StableCategory.CappedCycleTree
open private faceSimplex_mono from D5.S3.Geometry.FiniteConeCollapse

variable {V : Type} [DecidableEq V] {n : ℕ}

/-- A cap pivot is a centre different from the centre omitted by that cap. -/
private def capPivot (h3 : 3 ∣ n) (i : ZMod n) : Vertex n :=
  Sum.inl (ZMod.castHom h3 (ZMod 3) i + 1)

private theorem capPivot_mem (h3 : 3 ∣ n) (i : ZMod n) :
    capPivot h3 i ∈ capFacet h3 i := by
  refine mem_capFacet.mpr (.inr (.inr (.inr ⟨?_, mem_centres.mpr ⟨_, rfl⟩⟩)))
  intro h
  have h' := Sum.inl.inj h
  exact (by decide : (1 : ZMod 3) ≠ 0)
    (add_left_cancel (h'.trans (add_zero _).symm))

private theorem capPivot_notMem_tipEdge (h3 : 3 ∣ n) (i : ZMod n) :
    capPivot h3 i ∉ tipEdge i := by
  simp [capPivot, tipEdge]

private theorem tipEdge_notMem_core {h3 : 3 ∣ n} (hn : 6 ≤ n) (i : ZMod n) :
    tipEdge i ∉ cycleCore n := by
  intro ht
  have hc : residueCentre h3 i ∈ centres n := mem_centres.mpr ⟨_, rfl⟩
  have hface : insert (residueCentre h3 i) (tipEdge i) ∈ cappedCycle h3 :=
    cycleCore_le_capped (insert_centre_mem_core hc ht)
  have hcap := subset_cap_of_tipEdge hn hface (Finset.subset_insert _ _)
  have hmem := hcap (Finset.mem_insert_self _ _)
  simp [capFacet, residueCentre] at hmem

section

variable [Fintype V]

/-- Collapse a capped-cycle attachment relative to the old complex and its
tetrahedral gate. The intermediate complex also retains a facet over the gate. -/
theorem exists_capped_cycle_attachment_collapse {h3 : 3 ∣ n} (hn : 6 ≤ n)
    (e : Vertex n ↪ V) {R : PreAbstractSimplicialComplex V}
    (I : Finset (Vertex n)) (hI : I ∈ cappedCycle h3) (cardI : I.card = 4)
    (gate : I.map e ∈ R)
    (fresh : ∀ x : Vertex n, ({e x} : Finset V) ∈ R → x ∈ I) :
    Nonempty (Sequence (R ⊔ (cappedCycle h3).map e) R) := by
  classical
  let : NeZero n := ⟨by omega⟩
  obtain ⟨v, b, hv, hb, hbCentre, hQ⟩ := bridge_of_tetrahedron hn hI cardI
  let Q := insert v I
  let B := (cappedCycle h3).map e
  let Core := (cycleCore n).map e
  let A := R ⊔ B
  let L := R ⊔ Core ⊔ simplex (Q.map e)
  have hCoreB : Core ≤ B := map_mono e cycleCore_le_capped
  have hQB : simplex (Q.map e) ≤ B := simplex_le_of_face (map_face e hQ)
  have hLA : L ≤ A :=
    sup_le (sup_le le_sup_left (hCoreB.trans le_sup_right)) (hQB.trans le_sup_right)
  have hRL : R ≤ L :=
    (le_sup_left : R ≤ R ⊔ Core).trans le_sup_left
  have Qcard : Q.card = 5 := by
    simp only [Q, Finset.card_insert_of_notMem hv, cardI]
  have entrance_le {s : Finset (Vertex n)} (hs : s.map e ∈ R) : s ⊆ I :=
    fun _ hx => fresh _ (singleton_of_mem hs (Finset.mem_map_of_mem e hx))
  have cap_eq_entrance {i : ZMod n} (ht : tipEdge i ⊆ Q) : capFacet h3 i = Q := by
    have hsub : Q ⊆ capFacet h3 i := subset_cap_of_tipEdge hn hQ ht
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [card_cap hn i, Qcard])).symm
  have mark_outside {i : ZMod n} (hi : capFacet h3 i ≠ Q) :
      (tipEdge i).map e ∉ L := by
    rintro ((hold | hcore) | hentrance)
    · exact hi (cap_eq_entrance ((entrance_le hold).trans (Finset.subset_insert _ _)))
    · obtain ⟨t, ht, he⟩ := mem_mapped.mp hcore
      exact tipEdge_notMem_core (h3 := h3) hn i (Finset.map_injective e he ▸ ht)
    · exact hi (cap_eq_entrance (Finset.map_subset_map.mp hentrance.2))
  have new_cap {s : Finset V} (hs : s ∈ A) (hsL : s ∉ L) :
      ∃ i, (tipEdge i).map e ⊆ s ∧ s ⊆ (capFacet h3 i).map e ∧ capFacet h3 i ≠ Q := by
    have hsB : s ∈ B := Or.resolve_left hs (fun h => hsL (hRL h))
    obtain ⟨t, ht, rfl⟩ := mem_mapped.mp hsB
    have htCore : t ∉ cycleCore n := fun h => hsL (.inl (.inr (map_face e h)))
    obtain ⟨i, htip, hcap⟩ := outside_core_has_tipEdge ht htCore
    exact ⟨i, Finset.map_subset_map.mpr htip, Finset.map_subset_map.mpr hcap,
      fun he => hsL (.inr ⟨(B.isRelLowerSet_faces hsB).1,
        Finset.map_subset_map.mpr (he ▸ hcap)⟩)⟩
  let capIndex (s : Finset V) : ZMod n :=
    if hs : s ∈ A ∧ s ∉ L then (new_cap hs.1 hs.2).choose else 0
  have capIndex_spec {s : Finset V} (hs : s ∈ A) (hsL : s ∉ L) :
      (tipEdge (capIndex s)).map e ⊆ s ∧
        s ⊆ (capFacet h3 (capIndex s)).map e ∧ capFacet h3 (capIndex s) ≠ Q := by
    simpa only [capIndex, dite_eq_left (And.intro hs hsL)] using (new_cap hs hsL).choose_spec
  -- On each cap, toggle its chosen centre. Erasure preserves the tip edge.
  let apex (s : Finset V) := e (capPivot h3 (capIndex s))
  have removeCaps : Nonempty (Sequence A L) := by
    refine RelativeExteriorCollapse.exists_sequence hLA apex ?_ ?_ ?_
    · intro s hs hsL
      have hcap := (capIndex_spec hs hsL).2.1
      have hcapB : (capFacet h3 (capIndex s)).map e ∈ B := map_face e (capFacet_mem _ _)
      exact .inr ((B.isRelLowerSet_faces hcapB).2
        (Finset.insert_subset_iff.mpr ⟨Finset.mem_map_of_mem e (capPivot_mem _ _), hcap⟩)
        (Finset.insert_nonempty _ _))
    · intro s hs hsL
      obtain ⟨htip, _, hne⟩ := capIndex_spec hs hsL
      have hmark : (tipEdge (capIndex s)).map e ⊆ s.erase (apex s) :=
        Finset.subset_erase.mpr ⟨htip,
          fun h => capPivot_notMem_tipEdge _ _ ((Finset.mem_map' e).mp h)⟩
      have htipNE := (B.isRelLowerSet_faces (map_face e (tipEdge_mem h3 (capIndex s)))).1
      exact ⟨htipNE.mono hmark,
        fun h => mark_outside hne ((L.isRelLowerSet_faces h).2 hmark htipNE)⟩
    · intro s t hs hsL ht htL hst
      have hi := cap_tip_index_unique hn (Finset.map_subset_map.mp
        ((capIndex_spec hs hsL).1.trans (hst.trans (capIndex_spec ht htL).2.1)))
      exact congrArg (fun i => e (capPivot h3 i)) hi
  -- The remaining incoming faces share a centre that already lies in the gate.
  have removeCore : Nonempty (Sequence L R) := by
    refine RelativeExteriorCollapse.exists_sequence hRL (fun _ => e b) ?_ ?_ (by intros; rfl)
    · intro s hs hsR
      rcases hs with (hold | hcore) | hentrance
      · exact (hsR hold).elim
      · exact .inl (.inr (core_cone_mapped e hbCentre s hcore))
      · exact .inr ⟨Finset.insert_nonempty _ _,
          Finset.insert_subset_iff.mpr
            ⟨Finset.mem_map_of_mem e (Finset.mem_insert_of_mem hb), hentrance.2⟩⟩
    · intro s hs hsR
      have hsB : s ∈ B := Or.resolve_left (hLA hs) hsR
      obtain ⟨t, htB, rfl⟩ := mem_mapped.mp hsB
      have htI : ¬ t ⊆ I := fun h => hsR ((R.isRelLowerSet_faces gate).2
        (Finset.map_subset_map.mpr h) ((B.isRelLowerSet_faces hsB).1))
      obtain ⟨x, hxt, hxI⟩ := Finset.not_subset.mp htI
      have hxErase : e x ∈ (t.map e).erase (e b) :=
        Finset.mem_erase.mpr ⟨fun h => hxI (e.injective h ▸ hb), Finset.mem_map_of_mem e hxt⟩
      exact ⟨⟨e x, hxErase⟩, fun hh => hxI (fresh x (singleton_of_mem hh hxErase))⟩
  obtain ⟨caps⟩ := removeCaps
  obtain ⟨core⟩ := removeCore
  exact ⟨caps.append core⟩

/-- Any capped-cycle gluing collapses onto its initial tetrahedron. -/
theorem exists_capped_cycle_gluing_collapse {K : PreAbstractSimplicialComplex V}
    (built : CappedCycleGluing K) :
    ∃ S : Finset V, S.card = 4 ∧ Nonempty (Sequence K (simplex S)) := by
  induction built with
  | start S hS => exact ⟨S, hS, ⟨.refl _⟩⟩
  | attach _ _ _ hn e I hI cardI gate fresh ih =>
    obtain ⟨S, hS, ⟨collapseOld⟩⟩ := ih
    obtain ⟨collapseNew⟩ := exists_capped_cycle_attachment_collapse hn e I hI cardI gate fresh
    exact ⟨S, hS, ⟨collapseNew.append collapseOld⟩⟩

end

variable [Finite V]

/-- The geometric realization of a capped-cycle gluing is contractible. -/
theorem contractible_realization_of_capped_cycle_gluing {K : PreAbstractSimplicialComplex V}
    (built : CappedCycleGluing K) : ContractibleSpace (Space K) := by
  let : Fintype V := Fintype.ofFinite V
  obtain ⟨S, hS, ⟨collapse⟩⟩ := exists_capped_cycle_gluing_collapse built
  have hne : S.Nonempty := Finset.card_pos.mp (hS ▸ (by decide : 0 < 4))
  have heq : realization (simplex S) = faceSimplex S := by
    ext x
    rw [realization_mem_iff]
    exact ⟨fun ⟨_, ht, hx⟩ => faceSimplex_mono ht.2 hx,
      fun hx => ⟨S, ⟨hne, Finset.Subset.refl _⟩, hx⟩⟩
  have : ContractibleSpace (Space (simplex S)) := by
    change ContractibleSpace ↥(realization (simplex S))
    rw [heq]
    rw [faceSimplex_eq_convexHull]
    obtain ⟨x, hx⟩ := hne
    have hxHull := subset_convexHull ℝ _ (Set.mem_image_of_mem (fun v : V => Pi.single v (1 : ℝ))
      (show x ∈ (S : Set V) from hx))
    exact (convex_convexHull ℝ _).contractibleSpace ⟨_, hxHull⟩
  exact collapse.collapseEquiv.contractibleSpace

/-- The order complex of the face poset, realized as the barycentric
subdivision, is contractible. -/
theorem contractible_face_order_complex_of_capped_cycle_gluing
    {K : PreAbstractSimplicialComplex V} (built : CappedCycleGluing K) :
    ContractibleSpace (Space (sd K)) := by
  let : Fintype V := Fintype.ofFinite V
  let : ContractibleSpace (Space K) := contractible_realization_of_capped_cycle_gluing built
  exact (BarycentricRealization.realizationHomeomorph K).contractibleSpace

/-- A capped-cycle gluing containing a block has weak category one, as
witnessed by its contractible order complex, and stable category two. -/
theorem contractible_order_complex_and_stable_category_two_of_capped_cycle_gluing
    {K : PreAbstractSimplicialComplex V} (built : CappedCycleGluing K)
    {h3 : 3 ∣ n} (hn : 6 ≤ n) (e : Vertex n ↪ V)
    (block : (cappedCycle h3).map e ≤ K) :
    ContractibleSpace (Space (sd K)) ∧
      IsLeast {k : ℕ | ∃ r : ℕ, @HasCategoricalCover (finiteSpaceSubdivision (Face K) r).1
        (finiteSpaceSubdivision (Face K) r).2 k} 2 :=
  ⟨contractible_face_order_complex_of_capped_cycle_gluing built,
    stable_category_two_of_capped_cycle_gluing built hn e block⟩

end D5.S3.Topology.StableCategory.CappedCycleTreeCollapse
