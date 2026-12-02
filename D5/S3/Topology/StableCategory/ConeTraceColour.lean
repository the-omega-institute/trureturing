/- GID: D5/S3/Topology/StableCategory/ConeTraceColour
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/ConeTraceColour
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Monochromatic shared-vertex traces determine which cone can receive each colour. -/

import D5.S3.Topology.StableCategory.RootedColourCover

/-! Relative colour extensions across a union of two simplicial cones. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.Topology.StableCategory.ConeTraceColour

open BarycentricGraphDistance (Face)
open ConnectedCategoryGraft (Categorical)
open D5.S3.Geometry.FiniteAlexanderDualCollapse (simplex)
open FacetClusterFold (facesIn)
open RelativeCoverNecessity (FixedOrderMaps RelativeOrderFence)
open RootedColourCover (SimplexGate colourFaces)
open private singleton_mem cone_relative_fence categorical_in_cone from
  D5.S3.Topology.StableCategory.RootedColourCover
open private trans_fence from D5.S3.Topology.StableCategory.FacetClusterFold
open private categorical_of_endpoint from D5.S3.Topology.StableCategory.MovingAnchorMixedCone
open private map_fence from D5.S3.Topology.SubdivisionCategoricalCover

noncomputable section
local instance (priority := 2000) (V : Type*) : DecidableEq V := Classical.decEq V

variable {V : Type}

/-- A two-step fence peels one monochromatic region into the receiving cone.
The endpoint can use the departing cone's apex in either colour. -/
private theorem peel {X R C : PreAbstractSimplicialComplex V}
    (hC : C ≤ X) (hR : R ≤ X) (cover : ∀ s ∈ X, s ∈ R ∨ s ∈ C)
    (W : Finset V) (b : V) (coneC : ∀ s ∈ C, insert b s ∈ C)
    (shared : ∀ s ∈ R, s ∈ C → s ⊆ W)
    (label : V → Fin 2) (i : Fin 2)
    (trace : ∀ s ∈ C, (∀ x ∈ s, label x = i) → insert b (s ∩ W) ∈ R) :
    RelativeOrderFence (colourFaces X X label i) (facesIn X R) := by
  classical
  let D := colourFaces X X label i
  let E := facesIn X R
  have outside {s : D} (hs : s.val ∉ E) : s.val.val ∈ C :=
    (cover _ s.property.1).resolve_left hs
  have cross {s t : D} (hst : s ≤ t) (hs : s.val ∈ E) (ht : t.val ∉ E) :
      s.val.val ⊆ t.val.val ∩ W := by
    have hsC := (C.isRelLowerSet_faces (outside ht)).2 hst
      (X.isRelLowerSet_faces s.val.property).1
    exact Finset.subset_inter hst (shared _ hs hsC)
  let row (f : Finset V → Finset V) (mono : Monotone f)
      (keep : ∀ s, s ∩ W ⊆ f s)
      (mem : ∀ s : D, s.val ∉ E → f s.val.val ∈ X) : FixedOrderMaps D E := by
    let g (s : D) : Face X := if h : s.val ∈ E then s.val else ⟨f s.val.val, mem s h⟩
    refine ⟨⟨g, ?_⟩, fun _ hs => dite_eq_left hs⟩
    intro s t hst
    change g s ≤ g t
    by_cases ht : t.val ∈ E
    · have hs : s.val ∈ E := (R.isRelLowerSet_faces ht).2 hst
        (X.isRelLowerSet_faces s.val.property).1
      rw [show g s = s.val from dite_eq_left hs, show g t = t.val from dite_eq_left ht]
      exact hst
    · by_cases hs : s.val ∈ E
      · rw [show g s = s.val from dite_eq_left hs,
            show g t = ⟨f t.val.val, mem t ht⟩ from dite_eq_right ht]
        exact (cross hst hs ht).trans (keep t.val.val)
      · rw [show g s = ⟨f s.val.val, mem s hs⟩ from dite_eq_right hs,
            show g t = ⟨f t.val.val, mem t ht⟩ from dite_eq_right ht]
        exact mono hst
  have row_val (f : Finset V → Finset V) (mono : Monotone f)
      (keep : ∀ s, s ∩ W ⊆ f s)
      (mem : ∀ s : D, s.val ∉ E → f s.val.val ∈ X)
      (s : D) (hs : s.val ∉ E) : ((row f mono keep mem).val s).val = f s.val.val := by
    change (if h : s.val ∈ E then s.val else (⟨f s.val.val, mem s h⟩ : Face X)).val = _
    rw [dite_eq_right hs]
  let liftFace (s : Finset V) := insert b s
  let trimFace (s : Finset V) := insert b (s ∩ W)
  have lift_mono : Monotone liftFace := fun _ _ h => Finset.insert_subset_insert b h
  have trim_mono : Monotone trimFace := fun _ _ h =>
    Finset.insert_subset_insert b (Finset.inter_subset_inter h le_rfl)
  have lift_keeps (s : Finset V) : s ∩ W ⊆ liftFace s :=
    Finset.inter_subset_left.trans (Finset.subset_insert _ _)
  have trim_keeps (s : Finset V) : s ∩ W ⊆ trimFace s := Finset.subset_insert _ _
  have lift_mem (s : D) (hs : s.val ∉ E) : liftFace s.val.val ∈ X :=
    hC (coneC _ (outside hs))
  have trim_lands (s : D) (hs : s.val ∉ E) : trimFace s.val.val ∈ R :=
    trace _ (outside hs) fun x hx => of_decide_eq_true (s.property.2 x hx)
  have trim_mem (s : D) (hs : s.val ∉ E) : trimFace s.val.val ∈ X := hR (trim_lands s hs)
  let up := row liftFace lift_mono lift_keeps lift_mem
  let down := row trimFace trim_mono trim_keeps trim_mem
  have up_val (s : D) (hs : s.val ∉ E) : (up.val s).val = liftFace s.val.val :=
    row_val liftFace lift_mono lift_keeps lift_mem s hs
  have down_val (s : D) (hs : s.val ∉ E) : (down.val s).val = trimFace s.val.val :=
    row_val trimFace trim_mono trim_keeps trim_mem s hs
  have inc_le : (FixedOrderMaps.inclusion D E).val ≤ up.val := by
    intro s
    by_cases hs : s.val ∈ E
    · rw [up.property s hs]
      exact le_rfl
    · change s.val.val ⊆ (up.val s).val
      rw [up_val s hs]
      exact Finset.subset_insert _ _
  have down_le : down.val ≤ up.val := by
    intro s
    by_cases hs : s.val ∈ E
    · rw [up.property s hs, down.property s hs]
    · change (down.val s).val ⊆ (up.val s).val
      rw [down_val s hs, up_val s hs]
      exact Finset.insert_subset_insert b Finset.inter_subset_left
  refine ⟨down, .trans _ _ _ (.rel _ _ inc_le) (.symm _ _ (.rel _ _ down_le)), ?_⟩
  intro s
  by_cases hs : s.val ∈ E
  · rwa [down.property s hs]
  · change (down.val s).val ∈ R
    rw [down_val s hs]
    exact trim_lands s hs

/-- If one cone can receive a colour after the shared-vertex restriction,
its colour region is categorical. The fence can fix the full prescribed
colour trace, even if the other colour uses the other cone. -/
theorem categorical_colour_of_cone_trace {X R C : PreAbstractSimplicialComplex V}
    (hC : C ≤ X) (hR : R ≤ X) (cover : ∀ s ∈ X, s ∈ R ∨ s ∈ C)
    (W gate : Finset V) (a b : V) (tipR : ({a} : Finset V) ∈ R)
    (coneR : ∀ s ∈ R, insert a s ∈ R) (coneC : ∀ s ∈ C, insert b s ∈ C)
    (shared : ∀ s ∈ R, s ∈ C → s ⊆ W)
    (label : V → Fin 2) (i : Fin 2)
    (trace : ∀ s ∈ C, (∀ x ∈ s, label x = i) → insert b (s ∩ W) ∈ R)
    (gateTrace : (∃ x ∈ gate, label x = i) → gate.filter (fun x => label x = i) ∈ R) :
    Categorical (colourFaces X X label i) ∧
      ((∃ x ∈ gate, label x = i) →
        RelativeOrderFence (colourFaces X X label i) (colourFaces X (simplex gate) label i)) := by
  classical
  have move := peel hC hR cover W b coneC shared label i trace
  constructor
  · obtain ⟨last, path, lands⟩ := move
    exact categorical_of_endpoint (map_fence Subtype.val (fun _ _ h => .rel _ _ h) path)
      lands (categorical_in_cone hR a tipR coneR (D := facesIn X R) fun _ hs => hs)
  intro present
  let g := gate.filter (fun x => label x = i)
  have g_mem : g ∈ R := gateTrace present
  obtain ⟨v, hv⟩ := (R.isRelLowerSet_faces g_mem).1
  have hg : g ∈ simplex g := ⟨⟨v, hv⟩, le_rfl⟩
  let d : SimplexGate (simplex g) R :=
    ⟨g, hg, g_mem, fun _ hx _ => Finset.singleton_subset_iff.mp hx.2⟩
  have relative := cone_relative_fence d hR g_mem a coneR (fun _ => i) i
    (fun _ hs => hs.1) (show v ∈ d.gate from hv) rfl
  have source (K : PreAbstractSimplicialComplex V) :
      colourFaces X K (fun _ => i) i = facesIn X K := by
    ext s
    change (s.val ∈ K ∧ (∀ x ∈ s.val, decide (i = i) = true)) ↔ s.val ∈ K
    simp
  rw [source, source] at relative
  have target : colourFaces X (simplex gate) label i = facesIn X (simplex g) := by
    ext s
    constructor
    · intro hs
      exact ⟨hs.1.1, fun x hx => Finset.mem_filter.mpr ⟨hs.1.2 hx,
        of_decide_eq_true (hs.2 x hx)⟩⟩
    · intro hs
      exact ⟨⟨hs.1, hs.2.trans (Finset.filter_subset _ _)⟩,
        fun x hx => decide_eq_true ((Finset.mem_filter.mp (hs.2 hx)).2)⟩
  rw [target]
  exact trans_fence (fun _ hs => (R.isRelLowerSet_faces g_mem).2 hs.2 hs.1) move relative

/-- A monochromatic new face supported on the shared vertices obstructs
any monotone receiving map that fixes the old monochromatic region. -/
theorem no_fixed_receiving_map_of_missing_trace {X R : PreAbstractSimplicialComplex V}
    (label : V → Fin 2) (i : Fin 2) (s : colourFaces X X label i)
    (shared : ∀ x ∈ s.val.val, ({x} : Finset V) ∈ R) (missing : s.val.val ∉ R) :
    ¬ RelativeOrderFence (colourFaces X X label i) (facesIn X R) := by
  intro ⟨f, _, lands⟩
  apply missing
  refine (R.isRelLowerSet_faces (lands s)).2 ?_ (X.isRelLowerSet_faces s.val.property).1
  intro x hx
  let q : colourFaces X X label i := ⟨⟨{x}, singleton_mem s.val.property hx⟩,
    singleton_mem s.val.property hx, fun y hy => by
      simpa only [Finset.mem_singleton.mp hy] using s.property.2 x hx⟩
  have le_q : q ≤ s := Finset.singleton_subset_iff.mpr hx
  have hfixed : f.val q = q.val := f.property q (shared x hx)
  have hle := f.val.monotone le_q
  rw [hfixed] at hle
  exact hle (Finset.mem_singleton_self x)

end
end D5.S3.Topology.StableCategory.ConeTraceColour
