/- GID: D5/S3/Topology/StableCategory/MarkedNerveGraphAbsorption
   generality: I
   mirror-B: D5/B/S3/Topology/StableCategory/MarkedNerveGraphAbsorption
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two finite height-two order factors give a stable categorical two-cover. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Topology.StableCategory.MarkCofaceNerve
import D5.S3.Topology.StableCategory.MaximumProjectionRealization
import D5.S3.Topology.StableCategory.TetrahedralCategoricalCover
import D5.S3.Topology.StableCategory.ThreePieceCategoricalCover

/-! Order maps through two-colourable order complexes give categorical two-covers
after a common ordinary subdivision. The range of the ambient mark-union map
provides such a factor when its strict chains have at most two elements. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.Topology.StableCategory.MarkedNerveGraphAbsorption

open BarycentricGraphDistance (Face Vertex)
open BarycentricBaseRigidity (Contiguous sd skeleton vertexOfFace)
open BarycentricNeighborhoodIteration (iteratedAmbient)
open ConnectedCategoryGraft (Categorical HasCategoricalCover)
open ExceptionalEdgeCover (avoiding)
open MarkCofaceNerve (NerveFace aboveMarks unionMarks)
open OrderComplexNullhomotopy (orderComplex orderVertex)
open OrdinaryCollarRetraction (colourComplex)
open OrdinaryContiguityLift (comp_image ofTotal of_total_simplicial includeSubcomplex)
open OrdinarySubdivisionMap (iterate)
open OrdinarySubdivisionTransfer (finiteSpaceSubdivision transfer_lower_cover)
open D5.S3.Geometry.FiniteSimplicialJoin (Space)
open D5.S3.Geometry.FiniteSubcomplexCylinder (realization_nonempty_iff_faces_nonempty)
open GeometricGraphTermination (realizedVertexMap)
open PartialOrder (NonemptyFiniteChains)
open Relation (EqvGen ReflTransGen)

open private markUnion marksBelow unionMarks_comp_marksBelow_le from
  D5.S3.Topology.StableCategory.MarkCofaceNerve
open private map_fence from D5.S3.Topology.SubdivisionCategoricalCover
open private vertexIn mapCollar descending_collar_maps collar_chain_symm from
  D5.S3.Topology.StableCategory.OrdinaryCollarContiguity
open private image from D5.S3.Topology.OrdinarySubdivisionMap
open private inclusion_image identity_at_depth from
  D5.S3.Topology.StableCategory.TetrahedralCategoricalCover
open private finite_at_depth from D5.S3.Topology.StableCategory.TetrahedralRepeatedRefinement
open private linearMap_mem_faceImage from D5.S3.Topology.GeometricGraphTermination
open private orderComplex_face_eq_sd from
  D5.S3.Topology.StableCategory.MaximumProjectionRealization
open private contractible_at_depth from
  D5.S3.Topology.StableCategory.ThreePieceCategoricalCover

noncomputable section

local instance (priority := 2000) (X : Type*) : DecidableEq X := Classical.decEq X
attribute [local instance] Classical.propDecidable

private theorem collar_fence {V : Type} [Finite V] {K : PreAbstractSimplicialComplex V}
    (p : Face K → Bool) {f g : {x : Face K // p x = true} →o Face K}
    (fence : EqvGen (· ≤ ·) f g) :
    ReflTransGen Contiguous (mapCollar p f) (mapCollar p g) := by
  induction fence with
  | rel a b hab =>
    exact collar_chain_symm (descending_collar_maps p b a (OrderHom.le_def.mp hab))
  | refl => exact .refl
  | symm _ _ _ ih => exact collar_chain_symm ih
  | trans _ _ _ _ _ first second => exact first.trans second

private theorem order_image {P Q : Type} [PartialOrder P] [PartialOrder Q] (f : P →o Q)
    (s : Finset P) (hs : s ∈ orderComplex P) : image s f ∈ orderComplex Q := by
  refine ⟨hs.1.image _, ?_⟩
  simpa only [image, Finset.coe_image] using
    hs.2.image_of_map_rel (· ≤ ·) (· ≤ ·) f (fun _ _ h => f.monotone h)

private def extendColour {V Q : Type} [PartialOrder Q] {K : PreAbstractSimplicialComplex V}
    (p : Face K → Bool) (pre : {x : Face K // p x = true} →o Q) (fallback : Q) :
    Face K → Q :=
  fun x => if hx : p x = true then pre ⟨x, hx⟩ else fallback

private theorem extendColour_image {V Q : Type} [PartialOrder Q]
    {K : PreAbstractSimplicialComplex V} (p : Face K → Bool)
    (pre : {x : Face K // p x = true} →o Q) (fallback : Q)
    (s : Finset (Face K)) (hs : s ∈ colourComplex (sd K) p) :
    image s (extendColour p pre fallback) ∈ orderComplex Q := by
  have chain : s ∈ orderComplex (Face K) := orderComplex_face_eq_sd K ▸ hs.1
  refine ⟨chain.1.image _, ?_⟩
  intro a ha b hb hab
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  have hxy : x ≠ y := ne_of_apply_ne _ hab
  simpa only [extendColour, dite_eq_left (hs.2 x hx), dite_eq_left (hs.2 y hy)] using
    (chain.2 hx hy hxy).imp
      (fun h => pre.monotone (show (⟨x, hs.2 x hx⟩ : {x : Face K // p x = true}) ≤
        ⟨y, hs.2 y hy⟩ from h))
      (fun h => pre.monotone (show (⟨y, hs.2 y hy⟩ : {x : Face K // p x = true}) ≤
        ⟨x, hs.2 x hx⟩ from h))

private theorem collar_factor {V Q : Type} [Finite V] [PartialOrder Q]
    {K : PreAbstractSimplicialComplex V} (p : Face K → Bool)
    (pre : {x : Face K // p x = true} →o Q) (post : Q →o Face K) (fallback : Q)
    (fence : EqvGen (· ≤ ·)
      (OrderEmbedding.subtype {x : Face K | p x = true}).toOrderHom (post.comp pre)) :
    ReflTransGen Contiguous
      (ofTotal (K := colourComplex (sd K) p) id
        (fun s hs => inclusion_image (le_refl (sd K)) s hs.1))
      (ofTotal (post ∘ extendColour p pre fallback)
        (comp_image _ (extendColour_image p pre fallback) post
          (fun s hs => orderComplex_face_eq_sd K ▸ order_image post s hs))) := by
  have endpoint : mapCollar p (post.comp pre) =
      ofTotal (post ∘ extendColour p pre fallback)
        (comp_image _ (extendColour_image p pre fallback) post
          (fun s hs => orderComplex_face_eq_sd K ▸ order_image post s hs)) := by
    funext v
    apply Subtype.ext
    change post (pre (vertexIn v)) = post (extendColour p pre fallback v.val)
    have hv : p v.val = true := (vertexIn v).property
    simp only [extendColour, dite_eq_left hv]
    rfl
  rw [← endpoint]
  exact collar_fence p fence

private theorem cover_of_nonempty_order_factors {V Q R : Type}
    [Finite V] [Finite Q] [Finite R] [PartialOrder Q] [PartialOrder R]
    [Nonempty Q] [Nonempty R] (K : PreAbstractSimplicialComplex V)
    [ContractibleSpace (Space K)] (colour : Face K → Bool)
    (preQ : {x : Face K // colour x = true} →o Q) (postQ : Q →o Face K)
    (preR : {x : Face K // (!colour x) = true} →o R) (postR : R →o Face K)
    (fenceQ : EqvGen (· ≤ ·)
      (OrderEmbedding.subtype {x : Face K | colour x = true}).toOrderHom (postQ.comp preQ))
    (fenceR : EqvGen (· ≤ ·)
      (OrderEmbedding.subtype {x : Face K | (!colour x) = true}).toOrderHom (postR.comp preR))
    (rankQ : Q → Fin 2) (properQ : ∀ s ∈ orderComplex Q, Set.InjOn rankQ (s : Set Q))
    (rankR : R → Fin 2) (properR : ∀ s ∈ orderComplex R, Set.InjOn rankR (s : Set R)) :
    ∃ depth : ℕ, @HasCategoricalCover (finiteSpaceSubdivision (Face K) (depth + 2)).1
      (finiteSpaceSubdivision (Face K) (depth + 2)).2 2 := by
  let : Fintype V := Fintype.ofFinite V
  let : Fintype (Face K) := Fintype.ofFinite (Face K)
  let : Fintype Q := Fintype.ofFinite Q
  let : Fintype R := Fintype.ofFinite R
  let D := sd K
  let G := orderComplex Q
  let H := orderComplex R
  obtain ⟨q⟩ := ‹Nonempty Q›
  obtain ⟨r₀⟩ := ‹Nonempty R›
  let base := vertexOfFace K (postQ q)
  let qBase : Vertex G := orderVertex q
  let rBase : Vertex H := orderVertex r₀
  let inc := inclusion_image (le_refl D)
  let l := extendColour colour preQ q
  let r := extendColour (fun x => !colour x) preR r₀
  let g : Q → Face K := postQ
  let h : R → Face K := postR
  have hl := extendColour_image colour preQ q
  have hr := extendColour_image (fun x => !colour x) preR r₀
  have hg (s) (hs : s ∈ G) : image s g ∈ D := by
    change image s postQ ∈ sd K
    rw [← orderComplex_face_eq_sd]
    exact order_image postQ s hs
  have hh (s) (hs : s ∈ H) : image s h ∈ D := by
    change image s postR ∈ sd K
    rw [← orderComplex_face_eq_sd]
    exact order_image postR s hs
  have left := collar_factor colour preQ postQ q fenceQ
  have right := collar_factor (fun x => !colour x) preR postR r₀ fenceR
  let : Fintype (iteratedAmbient K 1).1 := by
    change Fintype (Face K)
    infer_instance
  have : ContractibleSpace (Space D) := contractible_at_depth K 1
  obtain ⟨point, ⟨contract⟩⟩ := id_nullhomotopic (Space D)
  have connected : ∀ x y : Vertex D, (skeleton D).Reachable x y :=
    TetrahedralGraphIteration.skeleton_reachable_of_preconnected_realization D
  let realG := realizedVertexMap base (ofTotal g hg) (of_total_simplicial g hg)
  let realH := realizedVertexMap base (ofTotal h hh) (of_total_simplicial h hh)
  have nullG : realG.Homotopy (ContinuousMap.const (Space G) point) := by
    simpa only [ContinuousMap.id_comp, ContinuousMap.const_comp] using
      contract.compContinuousMap realG
  have nullH : realH.Homotopy (ContinuousMap.const (Space H) point) := by
    simpa only [ContinuousMap.id_comp, ContinuousMap.const_comp] using
      contract.compContinuousMap realH
  obtain ⟨depth, label, contracts⟩ :=
    TetrahedralRepeatedRefinement.eventually_contracts_bicolour id inc colour l r hl hr
      rankQ properQ rankR properR qBase rBase g hg h hh left right
      connected realG realH
      (fun _ hs _ hz => linearMap_mem_faceImage base (ofTotal g hg) hs hz)
      (fun _ hs _ hz => linearMap_mem_faceImage base (ofTotal h hh) hs hz)
      point point nullG nullH
  let J := (iteratedAmbient D depth).2
  let := finite_at_depth D depth
  refine ⟨depth, transfer_lower_cover depth 2 ?_⟩
  change HasCategoricalCover
    (NonemptyFiniteChains (Face (iteratedAmbient (orderComplex (Face K)) depth).2)) 2
  rw [orderComplex_face_eq_sd K]
  apply InducedCategoricalCover.has_categorical_cover_of_partition (K := J) label
  intro k
  obtain ⟨c, hc⟩ := contracts k
  refine ⟨c, ?_⟩
  have eq : ofTotal (K := colourComplex J (fun x => decide (label x = k)))
      (iterate id inc depth).val (fun s hs => (iterate id inc depth).property s hs.1) =
      includeSubcomplex (show colourComplex J (fun x => decide (label x = k)) ≤ J
        from fun _ hs => hs.1) := by
    funext v
    exact Subtype.ext (congrFun (identity_at_depth D inc depth) v.val)
  exact eq ▸ hc

private theorem empty_colour_fence {V Q : Type} [PartialOrder Q] [IsEmpty Q]
    {K : PreAbstractSimplicialComplex V} (p : Face K → Bool) (b : Face K)
    (pre : {x : Face K // p x = true} →o Q) :
    EqvGen (· ≤ ·) (OrderEmbedding.subtype {x : Face K | p x = true}).toOrderHom
      ((OrderHom.const (Fin 1) b).comp (OrderHom.const _ 0)) := by
  have eq : (OrderEmbedding.subtype {x : Face K | p x = true}).toOrderHom =
      (OrderHom.const (Fin 1) b).comp (OrderHom.const _ 0) := by
    ext x
    exact isEmptyElim (pre x)
  rw [eq]
  exact .refl _

/-- If the inclusions of the two Boolean colour regions are fenced to order
maps through finite posets with properly two-coloured order complexes, the
face poset has a categorical lower two-cover after ordinary subdivision.
An empty parameter poset corresponds to an empty colour region. -/
theorem hasCategoricalCover_of_order_factors {V Q R : Type}
    [Finite V] [Finite Q] [Finite R] [PartialOrder Q] [PartialOrder R]
    (K : PreAbstractSimplicialComplex V) [ContractibleSpace (Space K)]
    (colour : Face K → Bool)
    (preQ : {x : Face K // colour x = true} →o Q) (postQ : Q →o Face K)
    (preR : {x : Face K // (!colour x) = true} →o R) (postR : R →o Face K)
    (fenceQ : EqvGen (· ≤ ·)
      (OrderEmbedding.subtype {x : Face K | colour x = true}).toOrderHom (postQ.comp preQ))
    (fenceR : EqvGen (· ≤ ·)
      (OrderEmbedding.subtype {x : Face K | (!colour x) = true}).toOrderHom (postR.comp preR))
    (rankQ : Q → Fin 2) (properQ : ∀ s ∈ orderComplex Q, Set.InjOn rankQ (s : Set Q))
    (rankR : R → Fin 2) (properR : ∀ s ∈ orderComplex R, Set.InjOn rankR (s : Set R)) :
    ∃ depth : ℕ, @HasCategoricalCover (finiteSpaceSubdivision (Face K) (depth + 2)).1
      (finiteSpaceSubdivision (Face K) (depth + 2)).2 2 := by
  let : Fintype V := Fintype.ofFinite V
  obtain ⟨p, _⟩ := id_nullhomotopic (Space K)
  obtain ⟨a, ha⟩ :=
    (realization_nonempty_iff_faces_nonempty K).mp
      ⟨p.val, p.property⟩
  let anchor : Face K := ⟨a, ha⟩
  let pointRank : Fin 1 → Fin 2 := fun _ => 0
  have pointProper (s : Finset (Fin 1)) : Set.InjOn pointRank (s : Set (Fin 1)) :=
    fun _ _ _ _ _ => Subsingleton.elim _ _
  by_cases hQ : Nonempty Q <;> by_cases hR : Nonempty R
  · exact cover_of_nonempty_order_factors K colour preQ postQ preR postR fenceQ fenceR
      rankQ properQ rankR properR
  · let : IsEmpty R := not_nonempty_iff.mp hR
    exact cover_of_nonempty_order_factors K colour preQ postQ (OrderHom.const _ 0)
      (OrderHom.const (Fin 1) anchor) fenceQ (empty_colour_fence _ anchor preR)
      rankQ properQ pointRank (fun s _ => pointProper s)
  · let : IsEmpty Q := not_nonempty_iff.mp hQ
    exact cover_of_nonempty_order_factors K colour (OrderHom.const _ 0)
      (OrderHom.const (Fin 1) anchor) preR postR (empty_colour_fence _ anchor preQ) fenceR
      pointRank (fun s _ => pointProper s) rankR properR
  · let : IsEmpty Q := not_nonempty_iff.mp hQ
    let : IsEmpty R := not_nonempty_iff.mp hR
    exact cover_of_nonempty_order_factors K colour (OrderHom.const _ 0)
      (OrderHom.const (Fin 1) anchor) (OrderHom.const _ 0) (OrderHom.const (Fin 1) anchor)
      (empty_colour_fence _ anchor preQ) (empty_colour_fence _ anchor preR)
      pointRank (fun s _ => pointProper s) pointRank (fun s _ => pointProper s)

private theorem orderComplex_rank_of_no_three {Q : Type} [PartialOrder Q]
    (height : ∀ ⦃a b c : Q⦄, a < b → b < c → False) :
    ∃ rank : Q → Fin 2, ∀ s ∈ orderComplex Q, Set.InjOn rank (s : Set Q) := by
  let rank (x : Q) : Fin 2 := if ∃ y, y < x then 1 else 0
  have different {x y : Q} (hxy : x < y) : rank x ≠ rank y := by
    have low : ¬ ∃ z, z < x := fun ⟨z, hz⟩ => height hz hxy
    simp [rank, low, show ∃ z, z < y from ⟨x, hxy⟩]
  refine ⟨rank, ?_⟩
  intro s hs x hx y hy same
  by_contra hne
  rcases hs.2 hx hy hne with hxy | hyx
  · exact different (lt_of_le_of_ne hxy hne) same
  · exact different (lt_of_le_of_ne hyx (fun he => hne he.symm)) same.symm

/-- Two fenced inclusions through finite posets of chain length at most two
give a stable categorical lower two-cover. -/
theorem hasCategoricalCover_of_height_two_factors {V Q R : Type}
    [Finite V] [Finite Q] [Finite R] [PartialOrder Q] [PartialOrder R]
    (K : PreAbstractSimplicialComplex V)
    [ContractibleSpace (Space K)] (colour : Face K → Bool)
    (preQ : {x : Face K // colour x = true} →o Q) (postQ : Q →o Face K)
    (preR : {x : Face K // (!colour x) = true} →o R) (postR : R →o Face K)
    (fenceQ : EqvGen (· ≤ ·)
      (OrderEmbedding.subtype {x : Face K | colour x = true}).toOrderHom (postQ.comp preQ))
    (fenceR : EqvGen (· ≤ ·)
      (OrderEmbedding.subtype {x : Face K | (!colour x) = true}).toOrderHom (postR.comp preR))
    (heightQ : ∀ ⦃a b c : Q⦄, a < b → b < c → False)
    (heightR : ∀ ⦃a b c : R⦄, a < b → b < c → False) :
    ∃ depth : ℕ, @HasCategoricalCover (finiteSpaceSubdivision (Face K) (depth + 2)).1
      (finiteSpaceSubdivision (Face K) (depth + 2)).2 2 := by
  obtain ⟨rankQ, properQ⟩ := orderComplex_rank_of_no_three heightQ
  obtain ⟨rankR, properR⟩ := orderComplex_rank_of_no_three heightR
  exact hasCategoricalCover_of_order_factors K colour preQ postQ preR postR fenceQ fenceR
    rankQ properQ rankR properR

private theorem cover_of_marked_order_factor {V Q : Type} [Finite V] [Finite Q]
    [PartialOrder Q] {K : PreAbstractSimplicialComplex V}
    [ContractibleSpace (Space K)] (E : Finset (Face K))
    (blue : Categorical (avoiding (E : Set (Face K))))
    (pre : aboveMarks E →o Q) (post : Q →o Face K)
    (fence : EqvGen (· ≤ ·) (OrderEmbedding.subtype (aboveMarks E)).toOrderHom
      (post.comp pre))
    (rank : Q → Fin 2) (proper : ∀ s ∈ orderComplex Q, Set.InjOn rank (s : Set Q)) :
    ∃ depth : ℕ, @HasCategoricalCover (finiteSpaceSubdivision (Face K) (depth + 2)).1
      (finiteSpaceSubdivision (Face K) (depth + 2)).2 2 := by
  obtain ⟨b, blueFence⟩ := blue
  let colour (x : Face K) : Bool := decide (x ∈ aboveMarks E)
  let asRed : {x : Face K // colour x = true} →o aboveMarks E :=
    ⟨fun x => ⟨x.val, of_decide_eq_true x.property⟩, fun _ _ h => h⟩
  let asBlue : {x : Face K // (!colour x) = true} →o avoiding (E : Set (Face K)) :=
    ⟨fun x => ⟨x.val, by
      change ¬ x.val ∈ aboveMarks E
      intro hx
      have red : colour x.val = true := decide_eq_true hx
      have opposite : (!colour x.val) = true := x.property
      simp [red] at opposite⟩, fun _ _ h => h⟩
  have redFactor : EqvGen (· ≤ ·)
      (OrderEmbedding.subtype {x : Face K | colour x = true}).toOrderHom
      (post.comp (pre.comp asRed)) :=
    map_fence (fun f : aboveMarks E →o Face K => f.comp asRed)
      (fun _ _ h => .rel _ _ (fun x => (OrderHom.le_def.mp h) (asRed x))) fence
  have blueFactor : EqvGen (· ≤ ·)
      (OrderEmbedding.subtype {x : Face K | (!colour x) = true}).toOrderHom
      ((OrderHom.const (Fin 1) b).comp (OrderHom.const _ 0)) :=
    map_fence (fun f : avoiding (E : Set (Face K)) →o Face K => f.comp asBlue)
      (fun _ _ h => .rel _ _ (fun x => (OrderHom.le_def.mp h) (asBlue x))) blueFence
  exact hasCategoricalCover_of_order_factors K colour (pre.comp asRed) post
    (OrderHom.const _ 0) (OrderHom.const (Fin 1) b) redFactor blueFactor rank proper
    (fun _ => 0) (fun _ _ _ _ _ _ _ => Subsingleton.elim _ _)

/-- Fencing the cofacet nerve identity through a graph yields a stable
categorical lower two-cover when the avoiding region is categorical. -/
theorem hasCategoricalCover_of_nerve_graph_factor {V : Type} [Finite V]
    (K : PreAbstractSimplicialComplex V) [ContractibleSpace (Space K)]
    (E : Finset (Face K)) (blue : Categorical (avoiding (E : Set (Face K))))
    (Γ : PreAbstractSimplicialComplex (Face K))
    (graph : ∀ s ∈ Γ, s.card ≤ 2)
    (q : NerveFace K E →o Face Γ) (j : Face Γ →o NerveFace K E)
    (fence : EqvGen (· ≤ ·) OrderHom.id (j.comp q)) :
    ∃ depth : ℕ, @HasCategoricalCover (finiteSpaceSubdivision (Face K) (depth + 2)).1
      (finiteSpaceSubdivision (Face K) (depth + 2)).2 2 := by
  let lift (f : NerveFace K E →o NerveFace K E) :=
    (unionMarks K E).comp (f.comp (marksBelow K E))
  have hstart : EqvGen (· ≤ ·) (OrderEmbedding.subtype (aboveMarks E)).toOrderHom
      (lift OrderHom.id) :=
    .symm _ _ (.rel _ _ (unionMarks_comp_marksBelow_le K E))
  have hfactor : EqvGen (· ≤ ·) (lift OrderHom.id) (lift (j.comp q)) :=
    map_fence lift (fun _ _ h => .rel _ _ (fun x =>
      (unionMarks K E).monotone ((OrderHom.le_def.mp h) (marksBelow K E x)))) fence
  obtain ⟨rank, proper⟩ := (ColourGraphJoin.subdivision_rank_colouring Γ graph).2
  exact cover_of_marked_order_factor E blue (q.comp (marksBelow K E)) ((unionMarks K E).comp j)
    (.trans _ _ _ hstart hfactor) rank (fun s hs => proper s (orderComplex_face_eq_sd Γ ▸ hs))

/-- The marked region factors, up to an order fence, through the range of
ambient mark unions. A height-two bound on this range suffices with a
categorical avoiding region, independent of the dimension of the nerve. -/
theorem hasCategoricalCover_of_mark_union_height_two {V : Type} [Finite V]
    (K : PreAbstractSimplicialComplex V) [ContractibleSpace (Space K)]
    (E : Finset (Face K)) (blue : Categorical (avoiding (E : Set (Face K))))
    (height : ∀ ⦃a b c : Set.range (unionMarks K E)⦄, a < b → b < c → False) :
    ∃ depth : ℕ, @HasCategoricalCover (finiteSpaceSubdivision (Face K) (depth + 2)).1
      (finiteSpaceSubdivision (Face K) (depth + 2)).2 2 := by
  let T := Set.range (unionMarks K E)
  let pre : aboveMarks E →o T :=
    ⟨fun x => ⟨unionMarks K E (marksBelow K E x), ⟨marksBelow K E x, rfl⟩⟩,
      fun _ _ h => (unionMarks K E).monotone ((marksBelow K E).monotone h)⟩
  let post := (OrderEmbedding.subtype T).toOrderHom
  obtain ⟨rank, proper⟩ := orderComplex_rank_of_no_three height
  exact cover_of_marked_order_factor E blue pre post
    (.symm _ _ (.rel _ _ (unionMarks_comp_marksBelow_le K E))) rank proper

/-- If every mark has at least `d` vertices and each ambient face has at most
`d + 1`, the ambient mark unions contain no strictly increasing triple. -/
theorem mark_union_no_three_of_card {V : Type} (K : PreAbstractSimplicialComplex V)
    (E : Finset (Face K)) (d : ℕ) (faceCard : ∀ x : Face K, x.val.card ≤ d + 1)
    (markCard : ∀ e ∈ E, d ≤ (e : Face K).val.card)
    {a b c : Set.range (unionMarks K E)} (hab : a < b) (hbc : b < c) : False := by
  obtain ⟨s, hs⟩ := a.property
  have hmem : s.val.Nonempty ∧ s.val ⊆ E ∧ markUnion s.val ∈ K := s.property
  obtain ⟨e, he⟩ := hmem.1
  have hsub : e.val ⊆ (unionMarks K E s).val :=
    Finset.subset_biUnion_of_mem Subtype.val he
  have lower : d ≤ a.val.val.card := hs ▸
    (markCard e (hmem.2.1 he)).trans (Finset.card_le_card hsub)
  have step₁ : a.val.val.card < b.val.val.card :=
    Finset.card_lt_card (show a.val.val ⊂ b.val.val from hab)
  have step₂ : b.val.val.card < c.val.val.card :=
    Finset.card_lt_card (show b.val.val ⊂ c.val.val from hbc)
  have next : d + 1 ≤ b.val.val.card := Nat.succ_le_of_lt (lt_of_le_of_lt lower step₁)
  exact (not_lt_of_ge ((faceCard c.val).trans next)) step₂

/-- The cardinality bound on marks and ambient faces yields a stable categorical
lower two-cover whenever the avoiding region is categorical. -/
theorem hasCategoricalCover_of_large_marks {V : Type} [Finite V]
    (K : PreAbstractSimplicialComplex V) [ContractibleSpace (Space K)]
    (E : Finset (Face K)) (d : ℕ) (faceCard : ∀ x : Face K, x.val.card ≤ d + 1)
    (markCard : ∀ e ∈ E, d ≤ (e : Face K).val.card)
    (blue : Categorical (avoiding (E : Set (Face K)))) :
    ∃ depth : ℕ, @HasCategoricalCover (finiteSpaceSubdivision (Face K) (depth + 2)).1
      (finiteSpaceSubdivision (Face K) (depth + 2)).2 2 :=
  hasCategoricalCover_of_mark_union_height_two K E blue
    (fun _ _ _ hab hbc => mark_union_no_three_of_card K E d faceCard markCard hab hbc)

end

end D5.S3.Topology.StableCategory.MarkedNerveGraphAbsorption
