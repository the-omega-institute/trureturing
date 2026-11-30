/- GID: D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeTripleRefinement
   generality: I
   mirror-B: D5/B/S3/Topology/StableCategory/JoinAttachments/RelativeConeTripleRefinement
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One tetrahedral refinement supplies a stable lower two-cover of a relative cone. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Topology.StableCategory.TetrahedralGraphIteration
import D5.S3.Topology.StableCategory.JoinAttachments.SameDepthNestedCarrierLift

/-! A faster refinement of the two graph parameters provides nested carriers
in a fixed ordinary subdivision of the retained base. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeTripleRefinement

open BarycentricGraphDistance (Face Vertex)
open BarycentricBaseRigidity (Contiguous faceImage sd skeleton subdividedVertex)
open BarycentricNeighborhoodIteration (iteratedAmbient)
open ConnectedCategoryGraft (HasCategoricalCover)
open D5.S3.Geometry.FiniteRelativeSimplicialCollapse (Fresh cone)
open D5.S3.Geometry.FiniteSimplicialJoin (Space)
open OrdinaryCollarRetraction (colourComplex)
open OrdinaryContiguityLift (Simplicial ofTotal iterated_ambient_add)
open OrdinarySubdivisionMap (cutFace iterate)
open RelativeConeNestedCarriers (NestedFaceCarriers oldRed
  two_cover_of_relative_cone_both_nested_carriers)
open RelativeDerivedConeColours (ImagesContiguous)
open RelativeDerivedContiguity (relativeDerived)
open SameDepthNestedCarrierLift (oldBlue red_nested_carriers_subdivide subdivisionLabel)
open TerminalCarrierIteration (chooseSelectorStep subdivision_connected)
open TetrahedralGraphIteration
  (refine_bicolour_graphs skeleton_reachable_of_preconnected_realization)
open Relation (ReflTransGen)

open private image from D5.S3.Topology.OrdinarySubdivisionMap
open private mem_faceImage_iff from D5.S3.Topology.GraphSubdivisionIntervals
open private paddedColour paddedColour_le paddedColour_rank inclusion_image identity_at_depth
  from D5.S3.Topology.StableCategory.TetrahedralCategoricalCover
open private finite_at_depth from D5.S3.Topology.StableCategory.TetrahedralRepeatedRefinement
open private extendRow extendRow_vertex extend_chain optionLabel option_colour option_chain
  optionCarriers subdivisionLabel_blue subdivisionLabel_red
  from D5.S3.Topology.StableCategory.JoinAttachments.SameDepthNestedCarrierLift
open private vertex_face from
  D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeNestedCarriers
open private exists_vertex_in_star from D5.S3.Topology.GeometricGraphTermination

noncomputable section

local instance (priority := 2000) (X : Type*) : DecidableEq X := Classical.decEq X
attribute [local instance] Classical.propDecidable

private theorem extend_identity_chain {W : Type} {P B : PreAbstractSimplicialComplex W}
    (inc : W → W) (hinc : ∀ s ∈ P, image s inc ∈ B) (hid : inc = id)
    {f : Vertex P → Vertex B} (path : ReflTransGen Contiguous (ofTotal inc hinc) f) :
    ReflTransGen (ImagesContiguous P B) id (extendRow f) := by
  have start : extendRow (ofTotal inc hinc) = id := by
    funext x
    by_cases hx : ({x} : Finset W) ∈ P
    · exact (extendRow_vertex (ofTotal inc hinc) ⟨x, hx⟩).trans (congrFun hid x)
    · rw [extendRow, dite_eq_right hx]
      rfl
  simpa only [start] using extend_chain path

private theorem nested_of_factor {W U : Type} [Finite W]
    {P B : PreAbstractSimplicialComplex W} {G : PreAbstractSimplicialComplex U}
    (post : U → W) (post_face : ∀ s ∈ G, image s post ∈ B)
    (factor : Vertex P → Vertex (sd G)) (hfactor : Simplicial factor)
    (pick : Vertex (sd G) → Vertex G) (member : ∀ v, (pick v).val ∈ v.val.val) :
    let endpoint := ofTotal post post_face ∘ pick ∘ factor
    ∃ carriers : NestedFaceCarriers P B,
      ∀ x, ({x} : Finset W) ∈ P → extendRow endpoint x ∈ carriers.carrier x := by
  intro endpoint
  let : Fintype W := Fintype.ofFinite W
  let carriers : NestedFaceCarriers P B :=
    { carrier := fun x => if hx : ({x} : Finset W) ∈ P then
        image (factor ⟨x, hx⟩).val.val post else ∅
      face := fun x hx => by
        rw [dite_eq_left hx]
        exact post_face _ (factor ⟨x, hx⟩).val.property
      nested := by
        intro s hs x hx y hy
        have hx' := vertex_face hs hx
        have hy' := vertex_face hs hy
        rw [dite_eq_left hx', dite_eq_left hy']
        let a := (factor ⟨x, hx'⟩).val
        let b := (factor ⟨y, hy'⟩).val
        have ha : a ∈ faceImage factor hs := (mem_faceImage_iff factor hs _).mpr
          ⟨⟨x, hx'⟩, hx, rfl⟩
        have hb : b ∈ faceImage factor hs := (mem_faceImage_iff factor hs _).mpr
          ⟨⟨y, hy'⟩, hy, rfl⟩
        by_cases he : a = b
        · have hab : a.val ⊆ b.val := by rw [he]
          exact Or.inl (Finset.image_subset_image hab)
        rcases (hfactor s hs).2.1 ha hb he with hab | hba
        · exact Or.inl (Finset.image_subset_image hab.le)
        · exact Or.inr (Finset.image_subset_image hba.le) }
  refine ⟨carriers, fun x hx => ?_⟩
  rw [show extendRow endpoint x = (endpoint ⟨x, hx⟩).val from extendRow_vertex endpoint ⟨x, hx⟩]
  change post (pick (factor ⟨x, hx⟩)).val ∈
    (if hx' : ({x} : Finset W) ∈ P then image (factor ⟨x, hx'⟩).val.val post else ∅)
  rw [dite_eq_left hx]
  exact Finset.mem_image_of_mem _ (member (factor ⟨x, hx⟩))

private theorem option_two_cover {W : Type} [Fintype W] (B : PreAbstractSimplicialComplex W)
    (label : W → Fin 2)
    (contracts : ∀ i : Fin 2, ∃ f : W → W,
      ReflTransGen (ImagesContiguous (colourComplex B (fun v => decide (label v = i))) B)
        id f ∧
      ∃ carriers : NestedFaceCarriers (colourComplex B (fun v => decide (label v = i))) B,
        ∀ x, ({x} : Finset W) ∈ colourComplex B (fun v => decide (label v = i)) →
          f x ∈ carriers.carrier x) :
    HasCategoricalCover (PartialOrder.NonemptyFiniteChains
      (Face (relativeDerived (cone none (B.map Option.some)) (B.map Option.some)))) 2 := by
  have fresh : Fresh none (B.map Option.some) := by
    rintro _ ⟨s, _, rfl⟩ h
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h
    cases hx
  apply two_cover_of_relative_cone_both_nested_carriers _ _ fresh (optionLabel label)
  intro i
  obtain ⟨f, path, carriers, picks⟩ := contracts i
  have eq : colourComplex (B.map Option.some) (fun x => decide (optionLabel label x = i)) =
      (colourComplex B (fun x => decide (label x = i))).map Option.some :=
    option_colour _ _ (fun _ => rfl)
  refine ⟨Option.map f, eq ▸ option_chain path, optionCarriers carriers eq, ?_⟩
  intro v hv
  have hs : {v} ∈ (colourComplex B (fun x => decide (label x = i))).map Option.some :=
    eq ▸ hv
  obtain ⟨s, hs, he⟩ := hs
  change s.image Option.some = {v} at he
  have hm : v ∈ s.image Option.some := by rw [he]; exact Finset.mem_singleton_self v
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
  exact Finset.mem_image_of_mem _ (picks x (vertex_face hs hx))

private abbrev ColourCertificates {W : Type} (B : PreAbstractSimplicialComplex W)
    (label : W → Fin 2) : Prop :=
  ∀ i : Fin 2, ∃ f : W → W,
    ReflTransGen (ImagesContiguous (colourComplex B (fun v => decide (label v = i))) B)
      id f ∧
    ∃ carriers : NestedFaceCarriers (colourComplex B (fun v => decide (label v = i))) B,
      ∀ x, ({x} : Finset W) ∈ colourComplex B (fun v => decide (label v = i)) →
        f x ∈ carriers.carrier x

private theorem certificates_subdivide {W : Type} [Finite W]
    (B : PreAbstractSimplicialComplex W) (label : W → Fin 2)
    (certificates : ColourCertificates B label) :
    ColourCertificates (sd B) (subdivisionLabel label) := by
  let swap : W → Fin 2 := fun v => if label v = 0 then 1 else 0
  have sw (v : W) : decide (swap v = 1) = decide (label v = 0) := by
    by_cases h : label v = 0 <;> simp [swap, h]
  have swap_colour : oldRed B swap = oldBlue B label := by
    exact congrArg (colourComplex B) (funext sw)
  have inside : oldBlue (sd B) (subdivisionLabel label) ≤
      oldRed (sd B) (subdivisionLabel swap) := by
    intro s hs
    refine ⟨hs.1, fun a ha => decide_eq_true ?_⟩
    have allBlue : a.val ∈ oldBlue B label :=
      (subdivisionLabel_blue label a).mp (of_decide_eq_true (hs.2 a ha))
    obtain ⟨x, hx⟩ := (B.isRelLowerSet_faces a.property).1
    apply (subdivisionLabel_red swap a).mpr
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, (sw x).trans (allBlue.2 x hx)⟩⟩
  intro i
  fin_cases i
  · have oldCert : ∃ f : W → W,
        ReflTransGen (ImagesContiguous (oldBlue B label) B) id f ∧
        ∃ carriers : NestedFaceCarriers (oldBlue B label) B,
          ∀ x, ({x} : Finset W) ∈ oldBlue B label → f x ∈ carriers.carrier x :=
      certificates (0 : Fin 2)
    rw [← swap_colour] at oldCert
    obtain ⟨f, path, carriers, select⟩ := oldCert
    obtain ⟨f', carriers', path', select'⟩ :=
      red_nested_carriers_subdivide swap f path carriers select
    let restricted : NestedFaceCarriers
        (oldBlue (sd B) (subdivisionLabel label)) (sd B) :=
      { carrier := carriers'.carrier
        face := fun x hx => carriers'.face x (inside hx)
        nested := fun s hs => carriers'.nested s (inside hs) }
    exact ⟨f', ReflTransGen.mono (fun _ _ step s hs => step s (inside hs)) _ _ path',
      restricted, fun x hx => select' x (inside hx)⟩
  · obtain ⟨f, path, carriers, select⟩ := certificates (1 : Fin 2)
    obtain ⟨f', carriers', path', select'⟩ :=
      red_nested_carriers_subdivide label f path carriers select
    exact ⟨f', path', carriers', select'⟩

private theorem certificate_iterates {W : Type} [Finite W]
    (B : PreAbstractSimplicialComplex W) (label : W → Fin 2)
    (certificates : ColourCertificates B label) (extra : ℕ) :
    ∃ q, ColourCertificates (iteratedAmbient B extra).2 q := by
  induction extra with
  | zero => exact ⟨label, certificates⟩
  | succ n ih =>
    let : Finite (iteratedAmbient B n).1 := finite_at_depth B n
    obtain ⟨q, cert⟩ := ih
    exact ⟨subdivisionLabel q, certificates_subdivide _ q cert⟩

private theorem four_colour_carriers {X : Type} [Finite X]
    (A : PreAbstractSimplicialComplex X) (rank : X → Fin 4)
    (proper : ∀ s ∈ A, Set.InjOn rank (s : Set X)) (anchor : Vertex A)
    (connected : ∀ x y : Vertex (iteratedAmbient A 3).2,
      (skeleton (iteratedAmbient A 3).2).Reachable x y) :
    ∃ label, ColourCertificates (iteratedAmbient A 3).2 label := by
  let : Finite (iteratedAmbient A 3).1 := finite_at_depth A 3
  let : Fintype (iteratedAmbient A 3).1 := Fintype.ofFinite _
  let p (x : X) := decide ((rank x).val < 2)
  let G := paddedColour A p anchor
  let H := paddedColour A (fun x => !p x) anchor
  let parity (x : X) : Fin 2 := ⟨(rank x).val % 2, Nat.mod_lt _ Nat.zero_lt_two⟩
  have properG := paddedColour_rank rank proper p anchor (by
    intro x y hx hy h
    have hx' : (rank x).val < 2 := of_decide_eq_true hx
    have hy' : (rank y).val < 2 := of_decide_eq_true hy
    apply Fin.ext
    exact (Nat.mod_eq_of_lt hx').symm.trans (h.trans (Nat.mod_eq_of_lt hy')))
  have properH := paddedColour_rank rank proper (fun x => !p x) anchor (by
    intro x y hx hy h
    have hx' : ¬ (rank x).val < 2 := by simpa [p] using hx
    have hy' : ¬ (rank y).val < 2 := by simpa [p] using hy
    have hxmax := (rank x).isLt
    have hymax := (rank y).isLt
    have hxle : 2 ≤ (rank x).val := Nat.le_of_not_gt hx'
    have hyle : 2 ≤ (rank y).val := Nat.le_of_not_gt hy'
    have hdivx : (rank x).val / 2 = 1 := Nat.div_eq_of_lt_le hxle hxmax
    have hdivy : (rank y).val / 2 = 1 := Nat.div_eq_of_lt_le hyle hymax
    have ex := Nat.mod_add_div (rank x).val 2
    have ey := Nat.mod_add_div (rank y).val 2
    rw [hdivx] at ex
    rw [hdivy] at ey
    apply Fin.ext
    exact ex.symm.trans ((congrArg (fun z : ℕ => z + 2 * 1) h).trans ey))
  have toG : ∀ s ∈ colourComplex A p, image s id ∈ G :=
    inclusion_image (fun _ hs => Or.inl hs)
  have toH : ∀ s ∈ colourComplex A (fun x => !p x), image s id ∈ H :=
    inclusion_image (fun _ hs => Or.inl hs)
  let baseG : Vertex G := ⟨anchor.val, Or.inr ⟨Finset.singleton_nonempty _, Finset.Subset.rfl⟩⟩
  let baseH : Vertex H := ⟨anchor.val, Or.inr ⟨Finset.singleton_nonempty _, Finset.Subset.rfl⟩⟩
  let inclA := inclusion_image (le_refl A)
  let inclG : ∀ s ∈ G, image s id ∈ A := inclusion_image (paddedColour_le p anchor)
  let inclH : ∀ s ∈ H, image s id ∈ A := inclusion_image (paddedColour_le _ anchor)
  let selectG := chooseSelectorStep G 3
  let selectH := chooseSelectorStep H 3
  obtain ⟨label, factorG, factorH, simplicialG, simplicialH, chainG, chainH⟩ :=
    refine_bicolour_graphs id inclA p id id toG toH parity parity properG properH
      id id inclG inclH baseG baseH ReflTransGen.refl ReflTransGen.refl connected
      selectG.map selectH.map selectG.member selectH.member
  let B := (iteratedAmbient A 3).2
  let Red := oldRed B label
  let Blue := oldBlue B label
  let g := iterate id inclG 3
  let h := iterate id inclH 3
  let redEnd : Vertex Red → Vertex B := ofTotal g.val g.property ∘ selectG.map ∘ factorG
  let blueEnd : Vertex Blue → Vertex B := ofTotal h.val h.property ∘ selectH.map ∘ factorH
  obtain ⟨redCarriers, redSelect⟩ :=
    nested_of_factor g.val g.property factorG simplicialG selectG.map selectG.member
  obtain ⟨blueCarriers, blueSelect⟩ :=
    nested_of_factor h.val h.property factorH simplicialH selectH.map selectH.member
  have hid := identity_at_depth A inclA 3
  have redPath : ReflTransGen (ImagesContiguous Red B) id (extendRow redEnd) :=
    extend_identity_chain _ _ hid chainG
  have bluePath : ReflTransGen (ImagesContiguous Blue B) id (extendRow blueEnd) :=
    extend_identity_chain _ _ hid chainH
  refine ⟨label, ?_⟩
  intro i
  fin_cases i
  · exact ⟨extendRow blueEnd, bluePath, blueCarriers, blueSelect⟩
  · exact ⟨extendRow redEnd, redPath, redCarriers, redSelect⟩

/-- One tetrahedral refinement gives nested carriers in a properly four-coloured base.
The two-cover after one ordinary cone subdivision persists at every later base depth. -/
theorem relative_cone_cover_of_four_colouring {X : Type} [Finite X]
    (A : PreAbstractSimplicialComplex X) (rank : X → Fin 4)
    (proper : ∀ s ∈ A, Set.InjOn rank (s : Set X)) (anchor : Vertex A)
    (connected : ∀ x y : Vertex (iteratedAmbient A 3).2,
      (skeleton (iteratedAmbient A 3).2).Reachable x y) (extra : ℕ) :
    letI : Finite (iteratedAmbient A (3 + extra)).1 := finite_at_depth A (3 + extra)
    letI : Fintype (iteratedAmbient A (3 + extra)).1 := Fintype.ofFinite _
    let B := (iteratedAmbient A (3 + extra)).2
    HasCategoricalCover (PartialOrder.NonemptyFiniteChains
      (Face (relativeDerived (cone none (B.map Option.some)) (B.map Option.some)))) 2 := by
  let : Finite (iteratedAmbient A 3).1 := finite_at_depth A 3
  obtain ⟨label, cert⟩ := four_colour_carriers A rank proper anchor connected
  have stages := certificate_iterates _ label cert extra
  rw [iterated_ambient_add A 3 extra] at stages
  obtain ⟨q, cert'⟩ := stages
  let : Finite (iteratedAmbient A (3 + extra)).1 := finite_at_depth A (3 + extra)
  let : Fintype (iteratedAmbient A (3 + extra)).1 := Fintype.ofFinite _
  exact option_two_cover _ q cert'

/-- At least four base subdivisions of a finite connected three-complex suffice
for a categorical lower two-cover after one ordinary cone-face-poset subdivision. -/
theorem relative_cone_cover_of_dimension_le_three {X : Type} [Finite X]
    (T : PreAbstractSimplicialComplex X) (b : Vertex T)
    (dimension : ∀ s ∈ T, s.card ≤ 4)
    (connected : ∀ x y : Vertex T, (skeleton T).Reachable x y) (extra : ℕ) :
    letI : Finite (iteratedAmbient T (4 + extra)).1 := finite_at_depth T (4 + extra)
    letI : Fintype (iteratedAmbient T (4 + extra)).1 := Fintype.ofFinite _
    let B := (iteratedAmbient T (4 + extra)).2
    HasCategoricalCover (PartialOrder.NonemptyFiniteChains
      (Face (relativeDerived (cone none (B.map Option.some)) (B.map Option.some)))) 2 := by
  let : Finite (Face T) := finite_at_depth T 1
  obtain ⟨rank, proper⟩ := (ColourGraphJoin.subdivision_rank_colouring T dimension).2
  have h := relative_cone_cover_of_four_colouring (sd T) rank proper (subdividedVertex b)
    (subdivision_connected T connected 4) extra
  let equal : iteratedAmbient (sd T) (3 + extra) = iteratedAmbient T (4 + extra) := by
    rw [show sd T = (iteratedAmbient T 1).2 from rfl, iterated_ambient_add, ← Nat.add_assoc]
  let cover (J : Σ U : Type, PreAbstractSimplicialComplex U) (finite : Finite J.1) :=
    let : Finite J.1 := finite
    let : Fintype J.1 := Fintype.ofFinite _
    HasCategoricalCover (PartialOrder.NonemptyFiniteChains
      (Face (relativeDerived (cone none (J.2.map Option.some)) (J.2.map Option.some)))) 2
  change cover _ _ at h ⊢
  have transport {P Q : Σ U : Type, PreAbstractSimplicialComplex U}
      (same : P = Q) (pfinite : Finite P.1) (qfinite : Finite Q.1) :
      cover P pfinite → cover Q qfinite := by
    subst Q
    exact id
  exact transport equal _ _ h

/-- Connected geometric realization supplies the nonempty connected base. -/
theorem relative_cone_cover_of_connected_realization {X : Type} [Finite X]
    (T : PreAbstractSimplicialComplex X) [ConnectedSpace (Space T)]
    (dimension : ∀ s ∈ T, s.card ≤ 4) (extra : ℕ) :
    letI : Finite (iteratedAmbient T (4 + extra)).1 := finite_at_depth T (4 + extra)
    letI : Fintype (iteratedAmbient T (4 + extra)).1 := Fintype.ofFinite _
    let B := (iteratedAmbient T (4 + extra)).2
    HasCategoricalCover (PartialOrder.NonemptyFiniteChains
      (Face (relativeDerived (cone none (B.map Option.some)) (B.map Option.some)))) 2 := by
  let : Fintype X := Fintype.ofFinite X
  obtain ⟨point⟩ := (inferInstance : Nonempty (Space T))
  obtain ⟨b, _⟩ := exists_vertex_in_star point
  exact relative_cone_cover_of_dimension_le_three T b dimension
    (skeleton_reachable_of_preconnected_realization T) extra

end

end D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeTripleRefinement
