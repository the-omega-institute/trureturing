/- GID: D5/S3/Topology/StableCategory/MarkedBarycenterDeletion
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/MarkedBarycenterDeletion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Unique facets give a simultaneous retraction after deleting marked barycentres. -/

import D5.S3.Topology.StableCategory.OrdinaryContiguityLift

/-! Deleting barycentres of proper faces with unique facets. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.Topology.StableCategory.MarkedBarycenterDeletion

open BarycentricGraphDistance (Face Vertex)
open BarycentricBaseRigidity (Contiguous MaximalFaceCriterion baseAtDepth baseAtDepth_le
  contiguity_chain_fixes_original_vertices faceImage includeVertex retainedVertex
  sd subdividedVertex vertexOfFace)
open BarycentricNeighborhoodIteration (iteratedAmbient iteratedSubcomplex subdivision_full)
open OrdinaryContiguityLift (Simplicial comp_chains includeSubcomplex
  include_subcomplex_simplicial lift_iterates ofTotal of_total_simplicial)
open OrdinarySubdivisionMap (iterate)
open Relation (ReflTransGen)

noncomputable section

local instance (priority := 2000) (X : Type*) : DecidableEq X := Classical.decEq X
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {V : Type*} {K : PreAbstractSimplicialComplex V}

/-- The full subcomplex of the subdivision on the unmarked face labels. -/
def deletion (K : PreAbstractSimplicialComplex V) (E : Set (Face K)) :
    PreAbstractSimplicialComplex (Face K) where
  faces := {s | s ∈ sd K ∧ ∀ e ∈ s, e ∉ E}
  isRelLowerSet_faces := by
    intro s hs
    exact ⟨hs.1.1, fun _ hts ht =>
      ⟨((sd K).isRelLowerSet_faces hs.1).2 hts ht, fun e he => hs.2 e (hts he)⟩⟩

/-- Replace each marked label by the selected facet. -/
def replaceMarked (E : Set (Face K)) (facet : E → Face K) (s : Face K) : Face K :=
  if hs : s ∈ E then facet ⟨s, hs⟩ else s

/-- Simultaneous replacement by the unique containing facets fixes all surviving
vertices, sends every flag into the induced deletion, and is contiguous to the
ambient identity in one step. -/
theorem replaceMarked_spec [Finite (Face K)] (E : Set (Face K)) (facet : E → Face K)
    (hfacet : ∀ e : E, e.val ≤ facet e ∧ IsMax (facet e) ∧
      ∀ F : Face K, IsMax F → e.val ≤ F → F = facet e)
    (hproper : ∀ e : E, ¬ IsMax e.val) :
    (∀ e : Face K, e ∉ E → replaceMarked E facet e = e) ∧
    (∀ s ∈ sd K, s.image (replaceMarked E facet) ∈ deletion K E) ∧
    Contiguous (id : Vertex (sd K) → Vertex (sd K))
      (fun x => vertexOfFace K (replaceMarked E facet x.val)) := by
  let := Fintype.ofFinite (Face K)
  have hfix (e : Face K) (he : e ∉ E) : replaceMarked E facet e = e :=
    dite_eq_right he
  have himage (e : Face K) : replaceMarked E facet e ∉ E := by
    by_cases he : e ∈ E
    · rw [replaceMarked, dite_eq_left he]
      exact fun hf => hproper ⟨facet ⟨e, he⟩, hf⟩ (hfacet ⟨e, he⟩).2.1
    · rw [hfix e he]
      exact he
  have coface_le_facet (e : E) {t : Face K} (het : e.val ≤ t) : t ≤ facet e := by
    obtain ⟨F, htF, hF⟩ :=
      Finset.exists_le_maximal (Finset.univ : Finset (Face K)) (Finset.mem_univ t)
    have hmax : IsMax F := fun d hd => hF.2 (Finset.mem_univ d) hd
    exact (hfacet e).2.2 F hmax (het.trans htF) ▸ htF
  have hunion (s : Finset (Face K)) (hs : s ∈ sd K) :
      s ∪ s.image (replaceMarked E facet) ∈ sd K := by
    have hne : (s ∪ s.image (replaceMarked E facet)).Nonempty :=
      hs.1.mono Finset.subset_union_left
    by_cases hmarked : ∃ e : E, e.val ∈ s
    · obtain ⟨e, he⟩ := hmarked
      have flag_le_facet (t : Face K) (ht : t ∈ s) : t ≤ facet e := by
        by_cases hte : t = e.val
        · rw [hte]
          exact (hfacet e).1
        · rcases hs.2.1 ht he hte with h | h
          · exact h.le.trans (hfacet e).1
          · exact coface_le_facet e h.le
      have hinsert : insert (facet e) s ∈ sd K := by
        refine ⟨Finset.insert_nonempty _ _, ?_, fun t _ => t.property⟩
        intro p hp q hq hpq
        rcases Finset.mem_insert.mp hp with rfl | hp
        · rcases Finset.mem_insert.mp hq with hq | hq
          · exact (hpq hq.symm).elim
          · exact Or.inr (lt_of_le_of_ne (flag_le_facet q hq) hpq.symm)
        · rcases Finset.mem_insert.mp hq with rfl | hq
          · exact Or.inl (lt_of_le_of_ne (flag_le_facet p hp) hpq)
          · exact hs.2.1 hp hq hpq
      refine ((sd K).isRelLowerSet_faces hinsert).2
        (Finset.union_subset (Finset.subset_insert _ _) ?_) hne
      intro t ht
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ht
      by_cases hdE : d ∈ E
      · have hsame : facet e = facet ⟨d, hdE⟩ :=
          (hfacet ⟨d, hdE⟩).2.2 _ (hfacet e).2.1 (flag_le_facet d hd)
        rw [replaceMarked, dite_eq_left hdE, ← hsame]
        exact Finset.mem_insert_self _ _
      · rw [hfix d hdE]
        exact Finset.mem_insert_of_mem hd
    · refine ((sd K).isRelLowerSet_faces hs).2 (Finset.union_subset (fun _ h => h) ?_) hne
      intro t ht
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ht
      rw [hfix d (fun hdE => hmarked ⟨⟨d, hdE⟩, hd⟩)]
      exact hd
  refine ⟨hfix, ?_, ?_⟩
  · intro s hs
    refine ⟨((sd K).isRelLowerSet_faces (hunion s hs)).2 Finset.subset_union_right
      (hs.1.image _), ?_⟩
    intro t ht
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp ht
    exact himage d
  · intro s hs
    have hid : faceImage (id : Vertex (sd K) → Vertex (sd K)) hs = s := by
      change s.attach.image Subtype.val = s
      rw [Finset.attach_image_val]
    have hr : faceImage (fun x : Vertex (sd K) =>
        vertexOfFace K (replaceMarked E facet x.val)) hs = s.image (replaceMarked E facet) := by
      change s.attach.image (replaceMarked E facet ∘ Subtype.val) = _
      rw [← Finset.image_image, Finset.attach_image_val]
    rw [hid, hr]
    exact hunion s hs

/-- The iterated deletion, realized in the ambient subdivision, is a subcomplex. -/
theorem iteratedDeletion_le (K : PreAbstractSimplicialComplex V) (E : Set (Face K)) (n : ℕ) :
    iteratedSubcomplex (sd K) (deletion K E) n ≤ (iteratedAmbient (sd K) n).2 := by
  cases n with
  | zero => exact fun _ hs => hs.1
  | succ n => exact (subdivision_full _ _).1

private theorem subdividedVertex_injective {J : PreAbstractSimplicialComplex V} :
    Function.Injective (subdividedVertex (J := J)) := by
  intro a b h
  apply Subtype.ext
  have hsingle : ({a.val} : Finset V) = {b.val} :=
    congrArg (fun x : Vertex (sd J) => x.val.val) h
  exact Finset.mem_singleton.mp (hsingle ▸ Finset.mem_singleton_self a.val)

private theorem retainedVertex_injective {J : PreAbstractSimplicialComplex V} (n : ℕ) :
    Function.Injective (retainedVertex (J := J) n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih => exact fun _ _ h => ih (subdividedVertex_injective h)

/-- In an ambient complex with incident-facet rigidity and two distinct
vertices, the inclusion of the deletion is noncategorical in contiguity at
every further ordinary subdivision. -/
theorem iteratedDeletion_not_categorical {X : Type} {K : PreAbstractSimplicialComplex X}
    [Finite (Face K)] (E : Set (Face K)) (facet : E → Face K)
    (hfacet : ∀ e : E, e.val ≤ facet e ∧ IsMax (facet e) ∧
      ∀ F : Face K, IsMax F → e.val ≤ F → F = facet e)
    (hproper : ∀ e : E, ¬ IsMax e.val) (hcriterion : MaximalFaceCriterion K K)
    {a b : Vertex K} (hab : a ≠ b) (n : ℕ) :
    ¬ ∃ c : Vertex (iteratedAmbient (sd K) n).2, ReflTransGen Contiguous
      (includeSubcomplex (iteratedDeletion_le K E n))
      (fun _ : Vertex (iteratedSubcomplex (sd K) (deletion K E) n) => c) := by
  rintro ⟨c, hcat⟩
  let J := (iteratedAmbient (sd K) n).2
  let L := iteratedSubcomplex (sd K) (deletion K E) n
  let r := replaceMarked E facet
  obtain ⟨_, hlands, hcont⟩ := replaceMarked_spec E facet hfacet hproper
  have hr : ∀ s ∈ sd K, s.image r ∈ sd K := fun s hs => (hlands s hs).1
  have hid : ∀ s ∈ sd K, s.image (id : Face K → Face K) ∈ sd K := by
    intro s hs
    simpa only [Finset.image_id] using hs
  have hstart : ReflTransGen Contiguous (ofTotal id hid) (ofTotal r hr) := by
    apply ReflTransGen.single
    exact hcont
  have hiterId (m : ℕ) : (iterate id hid m).val = id := by
    induction m with
    | zero => rfl
    | succ m ih =>
      funext s
      apply Subtype.ext
      change s.val.image (iterate id hid m).val = s.val
      rw [ih, Finset.image_id]
  have hiterLands (m : ℕ) (s : Finset (iteratedAmbient (sd K) m).1)
      (hs : s ∈ (iteratedAmbient (sd K) m).2) :
      s.image (iterate r hr m).val ∈ iteratedSubcomplex (sd K) (deletion K E) m := by
    induction m with
    | zero => exact hlands s hs
    | succ m ih =>
      have hface := (iterate r hr (m + 1)).property s hs
      refine ⟨hface.1, hface.2.1, ?_⟩
      intro t ht
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht
      change u.val.image (iterate r hr m).val ∈ _
      exact ih u.val u.property
  have hidentity :
      ofTotal (iterate id hid n).val (iterate id hid n).property =
        (id : Vertex J → Vertex J) := by
    funext v
    apply Subtype.ext
    change (iterate id hid n).val v.val = v.val
    rw [hiterId n]
    rfl
  have hlift := lift_iterates id r hid hr hstart n
  rw [hidentity] at hlift
  let retract : Vertex J → Vertex L := ofTotal (iterate r hr n).val (hiterLands n)
  have hretract : Simplicial retract := of_total_simplicial (iterate r hr n).val (hiterLands n)
  have hidVertex : Simplicial (id : Vertex J → Vertex J) := by
    intro s hs
    change s.attach.image Subtype.val ∈ J
    simpa only [Finset.attach_image_val] using hs
  have hafter : ReflTransGen Contiguous
      (ofTotal (iterate r hr n).val (iterate r hr n).property) (fun _ : Vertex J => c) :=
    comp_chains retract id hretract hidVertex hcat
  let hbase := baseAtDepth_le (le_rfl : K ≤ K) (n + 1)
  have hbaseChain : ReflTransGen Contiguous (includeVertex hbase)
      (fun _ : Vertex (baseAtDepth K K (n + 1)) => c) :=
    comp_chains (includeSubcomplex hbase) id
      (include_subcomplex_simplicial hbase) hidVertex (hlift.trans hafter)
  have hfix := contiguity_chain_fixes_original_vertices (le_rfl : K ≤ K)
    hcriterion (n + 1) hbaseChain
  have heq := (hfix a).symm.trans (hfix b)
  have hlabels : (retainedVertex n (subdividedVertex a)).val =
      (retainedVertex n (subdividedVertex b)).val :=
    congrArg (fun x : Vertex J => x.val) heq
  have hretained : retainedVertex n (subdividedVertex a) = retainedVertex n (subdividedVertex b) :=
    Subtype.ext hlabels
  exact hab (subdividedVertex_injective (retainedVertex_injective n hretained))

end

section CappedCycleSix

set_option maxRecDepth 8000

private def cappedFacets : Finset (Finset (Fin 9)) :=
  {{0, 1, 2, 3, 4}, {0, 1, 2, 4, 5}, {0, 1, 2, 5, 6},
   {0, 1, 2, 6, 7}, {0, 1, 2, 7, 8}, {0, 1, 2, 8, 3},
   {1, 2, 8, 3, 4}, {0, 2, 3, 4, 5}, {0, 1, 4, 5, 6},
   {1, 2, 5, 6, 7}, {0, 2, 6, 7, 8}, {0, 1, 7, 8, 3}}

private def capMarks : Finset (Finset (Fin 9)) :=
  {{8, 4}, {3, 5}, {4, 6}, {5, 7}, {6, 8}, {7, 3}}

/-- The six-cycle cone capped by six four-simplices. -/
def cappedCycleSix : PreAbstractSimplicialComplex (Fin 9) where
  faces := {s | s.Nonempty ∧ ∃ F ∈ cappedFacets, s ⊆ F}
  isRelLowerSet_faces := by
    rintro s ⟨hs, F, hF, hsub⟩
    exact ⟨hs, fun t ht hne => ⟨hne, F, hF, ht.trans hsub⟩⟩

/-- The six opposite-tip edges at the caps. -/
def cappedCycleMarks : Set (Face cappedCycleSix) := {s | s.val ∈ capMarks}

private theorem cappedFacet_card (F : {s // s ∈ cappedFacets}) : F.val.card = 5 := by
  have h : ∀ F ∈ cappedFacets, F.card = 5 := by decide
  exact h F.val F.property

private def cappedFacet (F : {s // s ∈ cappedFacets}) : Face cappedCycleSix :=
  ⟨F.val, ⟨Finset.card_pos.mp (by rw [cappedFacet_card]; decide), F.val, F.property,
    Finset.Subset.refl _⟩⟩

private theorem cappedFacet_isMax (F : {s // s ∈ cappedFacets}) : IsMax (cappedFacet F) := by
  intro s h
  obtain ⟨_, G, hG, hsg⟩ := s.property
  have hfg : F.val ⊆ G := (show F.val ⊆ s.val from h).trans hsg
  have heq := Finset.eq_of_subset_of_card_le hfg
    (show G.card ≤ F.val.card by rw [cappedFacet_card ⟨G, hG⟩, cappedFacet_card F])
  exact hsg.trans heq.ge

private theorem max_is_cappedFacet (s : Face cappedCycleSix) (hs : IsMax s) :
    ∃ F : {s // s ∈ cappedFacets}, s = cappedFacet F := by
  obtain ⟨_, F, hF, hsub⟩ := s.property
  exact ⟨⟨F, hF⟩, le_antisymm hsub (hs hsub)⟩

private theorem cappedCycleCriterion : MaximalFaceCriterion cappedCycleSix cappedCycleSix := by
  intro v w h
  by_contra hne
  have separate : ∀ v w : Fin 9, v ≠ w →
      ∃ F ∈ cappedFacets, v ∈ F ∧ w ∉ F := by decide
  obtain ⟨F, hF, hv, hw⟩ := separate v.val w (Ne.symm hne)
  obtain ⟨_, G, hG, hFG⟩ := h (cappedFacet ⟨F, hF⟩) (cappedFacet_isMax _) hv
  have contained : insert w F ⊆ G := by
    convert hFG using 2
    · exact congrArg (@Finset.instInsert (Fin 9)) (Subsingleton.elim _ _)
    · rfl
  have eqFG : F = G := Finset.eq_of_subset_of_card_le
    (Finset.subset_insert _ _ |>.trans contained)
    (by rw [cappedFacet_card ⟨G, hG⟩, cappedFacet_card ⟨F, hF⟩])
  exact hw (eqFG ▸ contained (Finset.mem_insert_self _ _))

private theorem cappedMark_facet (e : cappedCycleMarks) :
    ∃ F : Face cappedCycleSix, e.val ≤ F ∧ IsMax F ∧
      ∀ G : Face cappedCycleSix, IsMax G → e.val ≤ G → G = F := by
  have incidence : ∀ e ∈ capMarks,
      ∃ F ∈ cappedFacets, e ⊆ F ∧ ∀ G ∈ cappedFacets, e ⊆ G → G = F := by decide
  obtain ⟨F, hF, heF, hu⟩ := incidence e.val.val e.property
  refine ⟨cappedFacet ⟨F, hF⟩, heF, cappedFacet_isMax _, ?_⟩
  intro G hG heG
  obtain ⟨⟨G, hG'⟩, rfl⟩ := max_is_cappedFacet G hG
  exact Subtype.ext (hu G hG' heG)

private theorem cappedMark_not_max (e : cappedCycleMarks) : ¬ IsMax e.val := by
  intro he
  obtain ⟨F, hF⟩ := max_is_cappedFacet e.val he
  have hc : ∀ s ∈ capMarks, s.card = 2 := by decide
  have hm := hc e.val.val e.property
  rw [hF, show (cappedFacet F).val.card = 5 from cappedFacet_card F] at hm
  exact (by decide : 5 ≠ 2) hm

/-- Moving the six opposite-tip edge marks to their barycentres in the
capped six-cycle leaves an avoiding inclusion that is noncategorical
after any number of further ordinary subdivisions. -/
theorem cappedCycleSix_deletion_not_categorical (n : ℕ) :
    ¬ ∃ c : Vertex (iteratedAmbient (sd cappedCycleSix) n).2, ReflTransGen Contiguous
      (includeSubcomplex (iteratedDeletion_le cappedCycleSix cappedCycleMarks n))
      (fun _ : Vertex (iteratedSubcomplex (sd cappedCycleSix)
        (deletion cappedCycleSix cappedCycleMarks) n) => c) := by
  let a : Vertex cappedCycleSix := ⟨0, ⟨by decide, {0, 1, 2, 3, 4}, by decide, by decide⟩⟩
  let b : Vertex cappedCycleSix := ⟨1, ⟨by decide, {0, 1, 2, 3, 4}, by decide, by decide⟩⟩
  have hab : a ≠ b := by
    intro h
    exact (by decide : (0 : Fin 9) ≠ 1) (congrArg Subtype.val h)
  let facet (e : cappedCycleMarks) := (cappedMark_facet e).choose
  exact iteratedDeletion_not_categorical cappedCycleMarks facet
    (fun e => (cappedMark_facet e).choose_spec) cappedMark_not_max cappedCycleCriterion hab n

end CappedCycleSix

end D5.S3.Topology.StableCategory.MarkedBarycenterDeletion
