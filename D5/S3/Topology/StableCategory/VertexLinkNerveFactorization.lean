/- GID: D5/S3/Topology/StableCategory/VertexLinkNerveFactorization
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/VertexLinkNerveFactorization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.AlgebraicTopology.SimplicialComplex.Basic]
   utility: none
   digest: Component tags give a bounded-dimensional factor of a supported subdivision selector. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Topology.StableCategory.MaximumProjectionRealization
import D5.S3.Topology.StableCategory.RealizedOrderMapHomotopy

/-! The finite parameter nerve forced by component tags. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.Topology.StableCategory.VertexLinkNerveFactorization

open BarycentricGraphDistance (Face Vertex)
open BarycentricBaseRigidity (Contiguous faceImage sd retainedVertex)
open D5.S3.Geometry.FiniteSimplicialJoin (Space)
open GeometricGraphTermination (realizedVertexMap)
open GraphSubdivisionIntervals (originalSupport originalSupport_mem)
open MaximumProjectionRealization (supportedSelectorHomotopy)
open OrderComplexNullhomotopy (orderComplex)
open LebesgueStarAssignment (iteratedRealization)
open OrdinaryContiguityLift (Simplicial ofTotal of_total_simplicial subdivide)
open TerminalCarrierIteration (originalSupport_mono)
open scoped ContinuousMap
open private mem_faceImage_iff from D5.S3.Topology.GraphSubdivisionIntervals
open private extendVertexMap from D5.S3.Topology.GeometricGraphTermination
open private ofTotal_faceImage from D5.S3.Topology.StableCategory.OrdinaryContiguityLift
open private subdivide_simplicial from D5.S3.Topology.StableCategory.TerminalCarrierIteration
open private orderComplex_face_eq_sd from D5.S3.Topology.StableCategory.MaximumProjectionRealization
open private contiguousRealizationHomotopy from
  D5.S3.Topology.StableCategory.RealizedOrderMapHomotopy
open private depthFintype depthDecEq from
  D5.S3.Topology.StableCategory.LebesgueStarAssignment

noncomputable section

local instance (priority := 2000) (X : Type*) : DecidableEq X := Classical.decEq X

variable {P E V : Type} [PartialOrder P]
variable {L : PreAbstractSimplicialComplex V} {m : ℕ}

private theorem face_has_least {A : Type*} [PartialOrder A] {s : Finset A}
    (hne : s.Nonempty) (hchain : IsChain (· ≤ ·) (s : Set A)) :
    ∃ a ∈ s, ∀ b ∈ s, a ≤ b := by
  obtain ⟨a, ha⟩ := s.exists_minimal hne
  refine ⟨a, ha.1, fun b hb => ?_⟩
  by_cases h : a = b
  · exact h.le
  · exact (hchain ha.1 hb h).elim id (ha.2 hb)

/-- The simplicial image of the tag map on the order complex of a poset. -/
def parameterComplex (tag : P → E) : PreAbstractSimplicialComplex E where
  faces := {s | s.Nonempty ∧ ∃ t : Finset P, t ∈ orderComplex P ∧ t.image tag = s}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, fun t hts ht => ?_⟩
    obtain ⟨u, hu, hsu⟩ := hs.2
    let u' := u.filter (fun p => tag p ∈ t)
    have himage : u'.image tag = t := by
      ext b
      constructor
      · intro hb
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
        exact (Finset.mem_filter.mp hp).2
      · intro hb
        have hb' : b ∈ u.image tag := by
          rw [hsu]
          exact hts hb
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb'
        exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hb⟩, rfl⟩
    have hu' : u' ∈ orderComplex P :=
      ⟨Finset.image_nonempty.mp (himage.symm ▸ ht),
        hu.2.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))⟩
    exact ⟨ht, u', hu', himage⟩

structure TaggedData (m : ℕ) where
  support : P →o Face L
  tag : P → E
  colour : E → Fin m
  carrier : E → Face L
  support_carrier : ∀ p, support p ≤ carrier (tag p)
  monochromatic : ∀ {p q}, p ≤ q → colour (tag p) = colour (tag q) → tag p = tag q

private theorem tag_image_mem (tag : P → E) (s : Finset P) (hs : s ∈ orderComplex P) :
    s.image tag ∈ parameterComplex tag :=
  ⟨hs.1.image _, s, hs, rfl⟩

/-- The simplicial map carrying each source vertex to its tag. -/
def tagMap (tag : P → E) : Vertex (orderComplex P) → Vertex (parameterComplex tag) :=
  ofTotal tag (tag_image_mem tag)

theorem tagMap_simplicial (tag : P → E) : Simplicial (tagMap tag) :=
  of_total_simplicial tag (tag_image_mem tag)

/-- A finite source has only finitely many parameter vertices, even if
the ambient tag type contains infinitely many unused tags. -/
theorem finite_parameter_vertices [Finite P] (tag : P → E) :
    Finite (Vertex (parameterComplex tag)) := by
  apply Finite.of_surjective (tagMap tag)
  intro b
  obtain ⟨t, _, ht⟩ := b.property.2
  have hb : b.val ∈ t.image tag := ht.symm ▸ Finset.mem_singleton_self _
  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hb
  exact ⟨OrderComplexNullhomotopy.orderVertex p, Subtype.ext hp⟩

theorem parameter_face_card_le (d : TaggedData (P := P) (E := E) (L := L) m)
    (s : Finset E) (hs : s ∈ parameterComplex d.tag) : s.card ≤ m := by
  obtain ⟨t, ht, hts⟩ := hs.2
  have hinj : Set.InjOn d.colour (s : Set E) := by
    intro a ha b hb hab
    change a ∈ s at ha
    change b ∈ s at hb
    rw [← hts] at ha hb
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
    by_cases hpq : p = q
    · exact congrArg d.tag hpq
    rcases ht.2 hp hq hpq with hpq' | hqp'
    · exact d.monochromatic hpq' hab
    · exact (d.monochromatic hqp' hab.symm).symm
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_univ _).trans (by simp)

private def chosenVertex (s : Face L) : Vertex L := by
  let x := Classical.choose ((L.isRelLowerSet_faces s.property).1)
  exact ⟨x, (L.isRelLowerSet_faces s.property).2
    (Finset.singleton_subset_iff.mpr (Classical.choose_spec
      ((L.isRelLowerSet_faces s.property).1))) (Finset.singleton_nonempty _)⟩

private theorem chosenVertex_mem (s : Face L) : (chosenVertex s).val ∈ s.val := by
  exact Classical.choose_spec ((L.isRelLowerSet_faces s.property).1)

private def chainMinimum (s : Face (orderComplex P)) : P :=
  (face_has_least s.property.1 s.property.2).choose

private theorem chainMinimum_spec (s : Face (orderComplex P)) :
    chainMinimum s ∈ s.val ∧ ∀ p ∈ s.val, chainMinimum s ≤ p :=
  (face_has_least s.property.1 s.property.2).choose_spec

private theorem flag_has_least {A : Type*} {K : PreAbstractSimplicialComplex A}
    {s : Finset (Face K)} (hs : s ∈ sd K) :
    ∃ a ∈ s, ∀ b ∈ s, a ≤ b :=
  face_has_least hs.1 (hs.2.1.mono_rel (fun _ _ h => h.le))

theorem common_support_exists (d : TaggedData (P := P) (E := E) (L := L) m)
    (s : Face (parameterComplex d.tag)) :
    ∃ x : Vertex L, ∀ b ∈ s.val, x.val ∈ (d.carrier b).val := by
  obtain ⟨t, ht, hts⟩ := s.property.2
  let u : Face (orderComplex P) := ⟨t, ht⟩
  let p := chainMinimum u
  let x := chosenVertex (d.support p)
  refine ⟨x, ?_⟩
  intro b hb
  have hb' : b ∈ t.image d.tag := by
    rw [hts]
    exact hb
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb'
  have hpq : p ≤ q := (chainMinimum_spec u).2 q hq
  exact d.support_carrier q (d.support.monotone hpq (chosenVertex_mem _))

noncomputable def commonSelector (d : TaggedData (P := P) (E := E) (L := L) m)
    (x : Vertex (sd (parameterComplex d.tag))) : Vertex L :=
  Classical.choose (common_support_exists d x.val)

theorem commonSelector_supported (d : TaggedData (P := P) (E := E) (L := L) m)
    (x : Vertex (sd (parameterComplex d.tag))) (b : E) (hb : b ∈ x.val.val) :
    (commonSelector d x).val ∈ (d.carrier b).val :=
  Classical.choose_spec (common_support_exists d x.val) b hb

theorem commonSelector_simplicial (d : TaggedData (P := P) (E := E) (L := L) m) :
    Simplicial (commonSelector d) := by
  intro s hs
  obtain ⟨a, _, hleast⟩ := flag_has_least hs
  obtain ⟨b, hb⟩ := a.property.1
  have hsub : faceImage (commonSelector d) hs ⊆ (d.carrier b).val := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (mem_faceImage_iff (commonSelector d) hs y).mp hy
    exact commonSelector_supported d x b (hleast x.val hx hb)
  exact (L.isRelLowerSet_faces (d.carrier b).property).2 hsub
    (hs.1.attach.image _)

noncomputable def sourceSelector (d : TaggedData (P := P) (E := E) (L := L) m)
    (x : Vertex (sd (orderComplex P))) : Vertex L :=
  chosenVertex (d.support (chainMinimum x.val))

theorem sourceSelector_supported (d : TaggedData (P := P) (E := E) (L := L) m)
    (x : Vertex (sd (orderComplex P))) :
    (sourceSelector d x).val ∈ (d.support (chainMinimum x.val)).val :=
  chosenVertex_mem _

theorem sourceSelector_simplicial (d : TaggedData (P := P) (E := E) (L := L) m) :
    Simplicial (sourceSelector d) := by
  intro s hs
  obtain ⟨a, _, hleast⟩ := flag_has_least hs
  obtain ⟨p, hp⟩ := a.property.1
  have hsub : faceImage (sourceSelector d) hs ⊆ (d.support p).val := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (mem_faceImage_iff (sourceSelector d) hs y).mp hy
    let q := chainMinimum x.val
    have hqx : q ≤ p := (chainMinimum_spec x.val).2 p
      (hleast x.val hx hp)
    exact (d.support.monotone hqx) (sourceSelector_supported d x)
  exact (L.isRelLowerSet_faces (d.support p).property).2 hsub
    (hs.1.attach.image _)

theorem tag_subdivision_contiguous_sourceSelector
    (d : TaggedData (P := P) (E := E) (L := L) m) :
    Contiguous
      (commonSelector d ∘ subdivide (tagMap d.tag) (tagMap_simplicial d.tag))
      (sourceSelector d) := by
  intro s hs
  obtain ⟨a, _, hleast⟩ := flag_has_least hs
  obtain ⟨p, hp⟩ := a.property.1
  let b := d.tag p
  have hsub :
      faceImage (commonSelector d ∘ subdivide (tagMap d.tag) (tagMap_simplicial d.tag)) hs ∪
        faceImage (sourceSelector d) hs ⊆ (d.carrier b).val := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨x, hx, rfl⟩ :=
        (mem_faceImage_iff (commonSelector d ∘ subdivide (tagMap d.tag)
          (tagMap_simplicial d.tag)) hs y).mp hy
      apply commonSelector_supported d (subdivide (tagMap d.tag) (tagMap_simplicial d.tag) x) b
      change b ∈ faceImage (tagMap d.tag) x.val.property
      apply (mem_faceImage_iff (tagMap d.tag) x.val.property b).mpr
      refine ⟨OrderComplexNullhomotopy.orderVertex p, ?_, rfl⟩
      exact hleast x.val hx hp
    · obtain ⟨x, hx, rfl⟩ := (mem_faceImage_iff (sourceSelector d) hs y).mp hy
      have hqx : chainMinimum x.val ≤ p := (chainMinimum_spec x.val).2 p
        (hleast x.val hx hp)
      exact d.support_carrier p (d.support.monotone hqx (sourceSelector_supported d x))
  exact (L.isRelLowerSet_faces (d.carrier b).property).2 hsub
    ((hs.1.attach.image _).mono Finset.subset_union_left)

/-- The map on flags sends each chain to its face of tags. Its composite
with the overlap selector is contiguous to a selector from the least
point of each source chain. Every parameter face has at most `m` vertices. -/
theorem simplicial_factorization (d : TaggedData (P := P) (E := E) (L := L) m) :
    (∀ s ∈ parameterComplex d.tag, s.card ≤ m) ∧
    ∃ (pre : Vertex (sd (orderComplex P)) → Vertex (sd (parameterComplex d.tag)))
      (post : Vertex (sd (parameterComplex d.tag)) → Vertex L)
      (select : Vertex (sd (orderComplex P)) → Vertex L),
      Simplicial pre ∧ Simplicial post ∧ Simplicial select ∧
      (∀ u, (pre u).val.val = u.val.val.image d.tag) ∧
      (∀ I b, b ∈ I.val.val → (post I).val ∈ (d.carrier b).val) ∧
      (∀ u, ∃ p ∈ u.val.val, (select u).val ∈ (d.support p).val) ∧
      Contiguous (post ∘ pre) select := by
  refine ⟨parameter_face_card_le d, subdivide (tagMap d.tag) (tagMap_simplicial d.tag),
    commonSelector d, sourceSelector d, subdivide_simplicial _ _, commonSelector_simplicial d,
    sourceSelector_simplicial d, ?_, commonSelector_supported d, ?_,
    tag_subdivision_contiguous_sourceSelector d⟩
  · intro u
    exact ofTotal_faceImage d.tag (tag_image_mem d.tag) u.val.val u.val.property
  · intro u
    exact ⟨chainMinimum u.val, (chainMinimum_spec u.val).1, sourceSelector_supported d u⟩

/-- The carrier of a vertex of the second subdivision in the original complex. -/
def secondSubdivisionSupport (L : PreAbstractSimplicialComplex V) : Face (sd L) →o Face L where
  toFun u :=
    ⟨originalSupport L 2 {u},
      originalSupport_mem 2 (BarycentricBaseRigidity.vertexOfFace _ u).property⟩
  monotone' u w huw := by
    change originalSupport L 2 {u} ⊆ originalSupport L 2 {w}
    change originalSupport L 1 (({u} : Finset _).biUnion Subtype.val) ⊆
      originalSupport L 1 (({w} : Finset _).biUnion Subtype.val)
    simpa only [Finset.singleton_biUnion] using
      (originalSupport_mono L 1 (show u.val ⊆ w.val from huw))

/-- For a link complex `L`, the nonempty chains of its face poset are represented
by `Face (sd L)`. The composite on the third subdivision is contiguous to
a selector supported in the original link carriers. -/
theorem subdivision_factorization (tag : Face (sd L) → E) (colour : E → Fin m)
    (carrier : E → Face L)
    (hcarrier : ∀ p, secondSubdivisionSupport L p ≤ carrier (tag p))
    (hcolour : ∀ {p q}, p ≤ q → colour (tag p) = colour (tag q) → tag p = tag q) :
    (∀ s ∈ parameterComplex tag, s.card ≤ m) ∧
    ∃ (pre : Vertex (sd (sd (sd L))) → Vertex (sd (parameterComplex tag)))
      (post : Vertex (sd (parameterComplex tag)) → Vertex L)
      (select : Vertex (sd (sd (sd L))) → Vertex L),
      Simplicial pre ∧ Simplicial post ∧ Simplicial select ∧
      (∀ u, (pre u).val.val = u.val.val.image tag) ∧
      (∀ I b, b ∈ I.val.val → (post I).val ∈ (carrier b).val) ∧
      (∀ u, (select u).val ∈ originalSupport L 3 {u.val}) ∧
      Contiguous (post ∘ pre) select := by
  let d : TaggedData (P := Face (sd L)) (E := E) (L := L) m :=
    ⟨secondSubdivisionSupport L, tag, colour, carrier, hcarrier, hcolour⟩
  have factorization (K : PreAbstractSimplicialComplex (Face (sd L)))
      (hK : K = orderComplex (Face (sd L))) :
      (∀ s ∈ parameterComplex tag, s.card ≤ m) ∧
      ∃ (pre : Vertex (sd K) → Vertex (sd (parameterComplex tag)))
        (post : Vertex (sd (parameterComplex tag)) → Vertex L)
        (select : Vertex (sd K) → Vertex L),
        Simplicial pre ∧ Simplicial post ∧ Simplicial select ∧
        (∀ u, (pre u).val.val = u.val.val.image tag) ∧
        (∀ I b, b ∈ I.val.val → (post I).val ∈ (carrier b).val) ∧
        (∀ u, ∃ p ∈ u.val.val, (select u).val ∈ (secondSubdivisionSupport L p).val) ∧
        Contiguous (post ∘ pre) select := by
    subst K
    exact simplicial_factorization d
  obtain ⟨dim, pre, post, select, hpre, hpost, hselect, htag, hpost_mem, hmem, hcontig⟩ :=
    factorization _ (orderComplex_face_eq_sd (sd L)).symm
  refine ⟨dim, pre, post, select, hpre, hpost, hselect, htag, hpost_mem, ?_, hcontig⟩
  intro u
  obtain ⟨p, hp, hv⟩ := hmem u
  change (select u).val ∈ originalSupport L 2 (({u.val} : Finset _).biUnion Subtype.val)
  rw [Finset.singleton_biUnion]
  exact originalSupport_mono L 2 (Finset.singleton_subset_iff.mpr hp) hv

private theorem realized_comp {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {A : PreAbstractSimplicialComplex X} {B : PreAbstractSimplicialComplex Y}
    {C : PreAbstractSimplicialComplex Z} (b : Vertex B)
    {f : Vertex A → Vertex B} {g : Vertex B → Vertex C}
    (hf : Simplicial f) (hg : Simplicial g) :
    realizedVertexMap (g b) (g ∘ f) (hg.comp hf) =
      (realizedVertexMap (g b) g hg).comp (realizedVertexMap b f hf) := by
  have hlabels : extendVertexMap (g b) (g ∘ f) =
      extendVertexMap (g b) g ∘ extendVertexMap b f := by
    funext x
    simp only [Function.comp_apply]
    by_cases hx : ({x} : Finset X) ∈ A
    · let v : Vertex A := ⟨x, hx⟩
      have hv : extendVertexMap b f x = (f v).val := dite_eq_left hx
      rw [hv]
      have hleft : extendVertexMap (g b) (g ∘ f) x = (g (f v)).val := dite_eq_left hx
      have hright : extendVertexMap (g b) g (f v).val = (g (f v)).val :=
        dite_eq_left (f v).property
      exact hleft.trans hright.symm
    · have hv : extendVertexMap b f x = b.val := dite_eq_right hx
      rw [hv]
      have hleft : extendVertexMap (g b) (g ∘ f) x = (g b).val := dite_eq_right hx
      have hright : extendVertexMap (g b) g b.val = (g b).val := dite_eq_left b.property
      exact hleft.trans hright.symm
  apply ContinuousMap.ext
  intro p
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ (extendVertexMap (g b) (g ∘ f)) p.val =
    FunOnFinite.linearMap ℝ ℝ (extendVertexMap (g b) g)
      (FunOnFinite.linearMap ℝ ℝ (extendVertexMap b f) p.val)
  rw [hlabels, FunOnFinite.linearMap_comp]
  rfl

set_option maxHeartbeats 500000 in
/-- The realization of a link with the prescribed component carriers is
homotopy dominated by the tag-image complex. Each parameter face has at
most `m` vertices. -/
theorem homotopy_domination [Finite V] [Finite E] (fallback : Vertex L)
    (tag : Face (sd L) → E) (colour : E → Fin m) (carrier : E → Face L)
    (hcarrier : ∀ p, secondSubdivisionSupport L p ≤ carrier (tag p))
    (hcolour : ∀ {p q}, p ≤ q → colour (tag p) = colour (tag q) → tag p = tag q) :
    (∀ s ∈ parameterComplex tag, s.card ≤ m) ∧
    ∃ (i : C(Space L, Space (parameterComplex tag)))
      (r : C(Space (parameterComplex tag), Space L)),
      (r.comp i).Homotopic (ContinuousMap.id (Space L)) := by
  let G := parameterComplex tag
  let := Fintype.ofFinite V
  let := Fintype.ofFinite E
  let : Fintype (Face (sd (sd L))) := depthFintype L 3
  let : DecidableEq (Face (sd (sd L))) := depthDecEq L 3
  let : Fintype (Face G) := depthFintype G 1
  let : DecidableEq (Face G) := depthDecEq G 1
  obtain ⟨hdim, pre, post, select, hpre, hpost, hselect, _, _, hsupp, hcontig⟩ :=
    subdivision_factorization tag colour carrier hcarrier hcolour
  let b := pre (retainedVertex 3 fallback)
  let preReal := realizedVertexMap b pre hpre
  let postReal := realizedVertexMap (post b) post hpost
  let sourceHomeo := iteratedRealization L 3
  let parameterHomeo := iteratedRealization G 1
  let i := (toContinuousMap parameterHomeo).comp
    (preReal.comp (toContinuousMap sourceHomeo.symm))
  let r := postReal.comp (toContinuousMap parameterHomeo.symm)
  let H := (contiguousRealizationHomotopy (post b) (post ∘ pre) select
    (hpost.comp hpre) hselect hcontig).trans
    (supportedSelectorHomotopy 3 (post b) select hselect hsupp)
  refine ⟨hdim, i, r, ⟨(H.compContinuousMap (toContinuousMap sourceHomeo.symm)).cast ?_ ?_⟩⟩
  · have hcompose := congrArg
      (fun f : C(Space (sd (sd (sd L))), Space L) =>
        f.comp (toContinuousMap sourceHomeo.symm))
      (realized_comp (f := pre) (g := post) b hpre hpost)
    refine hcompose.trans ?_
    apply ContinuousMap.ext
    intro x
    exact congrArg (fun y => postReal y)
      (parameterHomeo.symm_apply_apply (preReal (sourceHomeo.symm x))).symm
  · apply ContinuousMap.ext
    intro x
    exact sourceHomeo.apply_symm_apply x

end

run_cmd do
  for decl in [``simplicial_factorization, ``subdivision_factorization, ``homotopy_domination] do
    let axioms ← Lean.collectAxioms decl
    unless axioms.all (fun a => #[``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axiom dependencies for {decl}: {axioms}"

end D5.S3.Topology.StableCategory.VertexLinkNerveFactorization
