/- GID: D5/S3/Geometry/Gluing/FiniteRadialAttachment
   generality: G
   mirror-B: D5/B/S3/Geometry/Gluing/FiniteRadialAttachment
   mirror-E: none(waiver:finite-radial-attachment)
   anchors: [mathlib/module/Mathlib.Topology.Category.TopCat.Limits.Basic]
   utility: none
   digest: Marked radial attachments of finite simplicial boundaries. -/

import D5.S3.Geometry.Gluing.FiniteAttachmentHomotopy
import D5.S3.Geometry.FiniteSimplicialJoin
import D5.S3.Geometry.FiniteVertexCylinder

/-! Marked radial cone charts and reduction of coned-cell attachments. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Topology
open scoped ContinuousMap unitInterval

namespace D5.S3.Geometry.Gluing.FiniteAttachmentHomotopy

universe u

variable {Y : Type u} [TopologicalSpace Y]

open FiniteConeCollapse
open FiniteSubcomplexCylinder (Space Subspace)
open FiniteConeUnionWedge (Collapse collapseMap)
open SingletonRetractionBasedInverse (BasedEquivalence)
open FiniteSimplicialJoin (simplicialJoin joinHomeomorph representative)
open CompactWedgeFiniteFactor (FamilyWedge point point_base)

private abbrev apexComplex : PreAbstractSimplicialComplex Unit :=
  FiniteComponentClosure.vertexComplex ()

private def apex : Space apexComplex :=
  FiniteVertexCylinder.vertexPoint _ () rfl

/-- Cone on the original boundary coordinates with a new, tagged apex. -/
abbrev radialCell {V : Type u} [DecidableEq V] (L : PreAbstractSimplicialComplex V) :=
  simplicialJoin apexComplex L

/-- The original boundary in the base of the coned realization. -/
abbrev radialBoundary {V : Type u} [DecidableEq V] (L : PreAbstractSimplicialComplex V) :=
  simplicialJoin (⊥ : PreAbstractSimplicialComplex Unit) L

private theorem radialBoundary_le {V : Type u} [DecidableEq V]
    (L : PreAbstractSimplicialComplex V) : radialBoundary L ≤ radialCell L := by
  intro s hs
  exact ⟨hs.1, hs.2.1.imp id (fun h => False.elim h), hs.2.2⟩

/-- The edge from the fresh apex to the marked boundary vertex. -/
def radialSpoke {V : Type u} [DecidableEq V] (v : V) :
    PreAbstractSimplicialComplex (Unit ⊕ V) where
  faces := {s | s.Nonempty ∧ s ⊆ {Sum.inl (), Sum.inr v}}
  isRelLowerSet_faces := fun {_} h => ⟨h.1, fun _ ht hn => ⟨hn, ht.trans h.2⟩⟩

private theorem spoke_le {V : Type u} [DecidableEq V]
    {L : PreAbstractSimplicialComplex V} {v : V} (hv : ({v} : Finset V) ∈ L) :
    radialSpoke v ≤ radialCell L := by
  intro s hs
  refine ⟨hs.1, ?_, ?_⟩
  · by_cases he : s.toLeft = ∅
    · exact Or.inl he
    · right
      change s.toLeft = {()}
      exact Finset.eq_singleton_iff_nonempty_unique_mem.mpr
        ⟨Finset.nonempty_iff_ne_empty.mpr he, fun a _ => Subsingleton.elim a ()⟩
  · by_cases he : s.toRight = ∅
    · exact Or.inl he
    · right
      apply (L.isRelLowerSet_faces hv).2 _ (Finset.nonempty_iff_ne_empty.mpr he)
      intro w hw
      have hm := hs.2 (Finset.mem_toRight.mp hw)
      simpa using hm

private theorem spoke_realization {V : Type u} [DecidableEq V] (v : V) :
    realization (radialSpoke v) = convexHull ℝ
      ((fun w : Unit ⊕ V => Pi.single w (1 : ℝ)) ''
        (↑({Sum.inl (), Sum.inr v} : Finset (Unit ⊕ V)) : Set (Unit ⊕ V))) := by
  ext x
  constructor
  · rintro ⟨s, hs, hx⟩
    apply convexHull_mono _ hx
    exact Set.image_mono (Finset.coe_subset.mpr hs.2)
  · intro hx
    exact ⟨{Sum.inl (), Sum.inr v}, ⟨by simp, le_rfl⟩, hx⟩

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (M : PreAbstractSimplicialComplex V)

/-- Put the boundary of a cone on the right-hand coordinate block. -/
def radialBoundaryInclusion : C(Space M, Subspace (radialCell M) (radialBoundary M)) := by
  let embed (x : Space M) : (Unit ⊕ V) → ℝ := Sum.elim (fun _ => 0) x.val
  have hmem (x : Space M) : embed x ∈ realization (radialBoundary M) := by
    obtain ⟨s, hs, hx⟩ := x.property
    rw [← faceSimplex_eq_convexHull] at hx
    refine ⟨(∅ : Finset Unit).disjSum s, ?_, ?_⟩
    · refine ⟨?_, Or.inl Finset.toLeft_disjSum, Or.inr ?_⟩
      swap
      · simpa only [Finset.toRight_disjSum] using hs
      obtain ⟨w, hw⟩ := (M.isRelLowerSet_faces hs).1
      exact ⟨Sum.inr w, by simpa using hw⟩
    · rw [← faceSimplex_eq_convexHull]
      refine ⟨?_, ?_, ?_⟩
      · intro w
        cases w with
        | inl => exact le_rfl
        | inr w => exact hx.1 w
      · simpa [embed, Fintype.sum_sum_type] using hx.2.1
      · intro w hw
        cases w with
        | inl => rfl
        | inr w => exact hx.2.2 w (by simpa using hw)
  have hamb (x : Space M) : embed x ∈ realization (radialCell M) := by
    obtain ⟨s, hs, hx⟩ := hmem x
    exact ⟨s, radialBoundary_le M hs, hx⟩
  have cont : Continuous embed := by
    apply continuous_pi
    rintro (w | w)
    · exact continuous_const
    · exact (continuous_apply w).comp continuous_subtype_val
  exact ⟨fun x => ⟨⟨embed x, hamb x⟩, hmem x⟩, (cont.subtype_mk _).subtype_mk _⟩

/-- Forget the zero apex coordinate on the radial boundary. -/
def radialBoundaryProjection :
    C(Subspace (radialCell M) (radialBoundary M), Space M) := by
  let project (x : Subspace (radialCell M) (radialBoundary M)) (v : V) := x.val.val (Sum.inr v)
  have hz (x : Subspace (radialCell M) (radialBoundary M)) :
      x.val.val (Sum.inl ()) = 0 := by
    obtain ⟨s, hs, hx⟩ := x.property
    rw [← faceSimplex_eq_convexHull] at hx
    apply hx.2.2
    have hleft : s.toLeft = ∅ := hs.2.1.resolve_right (fun h => h)
    simp [← Finset.mem_toLeft, hleft]
  have hm (x : Subspace (radialCell M) (radialBoundary M)) : project x ∈ realization M := by
    obtain ⟨s, hs, hx⟩ := x.property
    rw [← faceSimplex_eq_convexHull] at hx
    have hsum : (∑ v : V, project x v) = 1 := by
      simpa [Fintype.sum_sum_type, hz x, project] using hx.2.1
    have hface : s.toRight ∈ M := by
      rcases hs.2.2 with he | he
      · obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero
          (show (∑ v : V, project x v) ≠ 0 by rw [hsum]; norm_num)
        exact (hv (hx.2.2 _ (by simp [← Finset.mem_toRight, he]))).elim
      · exact he
    refine ⟨s.toRight, hface, ?_⟩
    rw [← faceSimplex_eq_convexHull]
    exact ⟨fun v => hx.1 _, hsum, fun v hv =>
      hx.2.2 _ (fun h => hv (Finset.mem_toRight.mpr h))⟩
  have hc : Continuous project := by
    apply continuous_pi
    intro v
    exact (continuous_apply (Sum.inr v)).comp
      (continuous_subtype_val.comp continuous_subtype_val)
  exact ⟨fun x => ⟨project x, hm x⟩, hc.subtype_mk _⟩

/-- The marked point on the original boundary realization. -/
def vertexAt (v : V) (hv : ({v} : Finset V) ∈ M) : Space M :=
  FiniteVertexCylinder.vertexPoint M v hv

private theorem spoke_overlap {v : V} (hv : ({v} : Finset V) ∈ M)
    (x : Space (radialCell M)) (hx : x ∈ Subspace (radialCell M) (radialBoundary M))
    (hs : x ∈ Subspace (radialCell M) (radialSpoke v)) :
    x = (radialBoundaryInclusion M (vertexAt M v hv)).val := by
  obtain ⟨s, hsb, hxb⟩ := hx
  change x.val ∈ realization (radialSpoke v) at hs
  rw [spoke_realization, ← faceSimplex_eq_convexHull] at hs
  rw [← faceSimplex_eq_convexHull] at hxb
  have hleft : s.toLeft = ∅ := hsb.2.1.resolve_right (fun h => h)
  have hz : x.val (Sum.inl ()) = 0 :=
    hxb.2.2 _ (by simp [← Finset.mem_toLeft, hleft])
  have hright (w : V) (hw : w ≠ v) : x.val (Sum.inr w) = 0 :=
    hs.2.2 _ (by simp [hw])
  have hvone : x.val (Sum.inr v) = 1 := by
    simpa only [Fintype.sum_sum_type, Fintype.sum_unique, hz, zero_add,
      Finset.sum_eq_single v (fun w _ hw => hright w hw)
        (fun h => (h (Finset.mem_univ _)).elim)] using hs.2.1
  apply Subtype.ext
  funext w
  rcases w with (_ | w)
  · exact hz
  · change x.val (Sum.inr w) = (Pi.single v (1 : ℝ) : V → ℝ) w
    by_cases he : w = v
    · subst w
      simpa using hvone
    · simpa [Pi.single_eq_of_ne he] using hright w he

private theorem base_on_spoke {v : V} (hv : ({v} : Finset V) ∈ M) :
    (radialBoundaryInclusion M (vertexAt M v hv)).val ∈
      Subspace (radialCell M) (radialSpoke v) := by
  change Sum.elim (fun _ : Unit => (0 : ℝ)) (Pi.single v 1) ∈ realization (radialSpoke v)
  have he : Sum.elim (fun _ : Unit => (0 : ℝ)) (Pi.single v 1) =
      Pi.single (Sum.inr v) (1 : ℝ) := by
    ext w
    rcases w with (w | w)
    · simp [Pi.single_eq_of_ne]
    · by_cases hw : w = v <;> simp [hw, Pi.single_eq_of_ne]
  rw [he, spoke_realization]
  exact subset_convexHull ℝ _ ⟨Sum.inr v, by simp, rfl⟩

/-- Height-parametrized cone chart, with the apex at zero and the attaching
boundary at one. The join realization supplies continuity and descends the
topological cone relation on representatives. -/
private def radialParameter (b : Space M) : C(I × Space M, Space (radialCell M)) :=
  let e := joinHomeomorph apexComplex M ⟨apex⟩ ⟨b⟩
  ⟨fun p => e (Quotient.mk _ (apex, p.2, p.1)),
    e.continuous.comp (continuous_quotient_mk'.comp
      (continuous_const.prodMk (continuous_snd.prodMk continuous_fst)))⟩

private theorem radialParameter_boundary (b x : Space M) :
    radialParameter M b (1, x) = (radialBoundaryInclusion M x).val := by
  apply Subtype.ext
  funext w
  change representative apexComplex M (apex, x, 1) w = _
  rcases w with (_ | w) <;> simp [representative, radialBoundaryInclusion]

private theorem apex_unique (a : Space apexComplex) : a = apex := by
  obtain ⟨s, _, ha⟩ := a.property
  rw [← faceSimplex_eq_convexHull] at ha
  apply Subtype.ext
  funext w
  cases w
  simpa [apex, FiniteVertexCylinder.vertexPoint] using ha.2.1

private theorem radialParameter_eq (b : Space M) (p q : I × Space M) :
    radialParameter M b p = radialParameter M b q ↔
      p.1 = q.1 ∧ (p.1 = 0 ∨ p.2 = q.2) := by
  let e := joinHomeomorph apexComplex M ⟨apex⟩ ⟨b⟩
  change e (Quotient.mk _ (apex, p.2, p.1)) = e (Quotient.mk _ (apex, q.2, q.1)) ↔ _
  rw [e.injective.eq_iff, Quotient.eq]
  change (p.1 = q.1 ∧ (p.1 = 1 ∨ apex = apex) ∧ (p.1 = 0 ∨ p.2 = q.2)) ↔ _
  simp

private theorem radialParameter_surjective (b : Space M) :
    Function.Surjective (radialParameter M b) := by
  let e := joinHomeomorph apexComplex M ⟨apex⟩ ⟨b⟩
  intro x
  obtain ⟨q, hq⟩ := e.surjective x
  obtain ⟨⟨a, z, t⟩, rfl⟩ := Quotient.mk_surjective q
  exact ⟨(t, z), (congrArg (fun a => e (Quotient.mk _ (a, z, t))) (apex_unique a).symm).trans hq⟩

/-- The radial parameter realizes the ordinary cone, with exactly the
height-zero fiber identified. The boundary at height one uses its original
coordinates on the right-hand block. -/
private def radialConeHomeomorph (b : Space M) :
    {e : Collapse {p : I × Space M | p.1 = 0} ≃ₜ Space (radialCell M) //
      ∀ x : Space M, e (collapseMap _ (1, x)) = (radialBoundaryInclusion M x).val} := by
  let S : Set (I × Space M) := {p | p.1 = 0}
  have fibers (p q : I × Space M) :
      radialParameter M b p = radialParameter M b q ↔
        (FiniteConeUnionWedge.subsetSetoid S).r p q := by
    rw [radialParameter_eq]
    constructor
    · rintro ⟨ht, hp | hx⟩
      · exact Or.inr ⟨hp, ht.symm.trans hp⟩
      · exact Or.inl (Prod.ext ht hx)
    · rintro (rfl | ⟨hp, hq⟩)
      · exact ⟨rfl, Or.inr rfl⟩
      · exact ⟨hp.trans hq.symm, Or.inl hp⟩
  let g : C(Collapse S, Space (radialCell M)) := ⟨Quotient.lift (radialParameter M b)
    (fun p q h => (fibers p q).2 h), (radialParameter M b).continuous.quotient_lift _⟩
  have hg : Function.Bijective g := by
    constructor
    · intro p q
      refine Quotient.inductionOn₂ p q fun x y h => Quotient.sound ((fibers x y).1 h)
    · intro x
      obtain ⟨p, hp⟩ := radialParameter_surjective M b x
      exact ⟨Quotient.mk _ p, hp⟩
  let _ := FiniteSimplicialJoin.realizationCompactSpace M
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg) g.continuous,
    radialParameter_boundary M b⟩

private theorem radialParameter_spoke {v : V} (hv : ({v} : Finset V) ∈ M)
    (x : Space (radialCell M)) :
    (∃ t : I, radialParameter M (vertexAt M v hv) (t, vertexAt M v hv) = x) ↔
      x ∈ Subspace (radialCell M) (radialSpoke v) := by
  let b := vertexAt M v hv
  have at_apex (t : I) : (radialParameter M b (t, b)).val (Sum.inl ()) = 1 - (t : ℝ) := by
    change (1 - (t : ℝ)) * (Pi.single () (1 : ℝ) : Unit → ℝ) () = _
    simp
  have at_vertex (t : I) : (radialParameter M b (t, b)).val (Sum.inr v) = (t : ℝ) := by
    change (t : ℝ) * (Pi.single v (1 : ℝ) : V → ℝ) v = _
    simp
  have off_edge (t : I) (w : V) (hw : w ≠ v) :
      (radialParameter M b (t, b)).val (Sum.inr w) = 0 := by
    change (t : ℝ) * (Pi.single v (1 : ℝ) : V → ℝ) w = _
    simp [Pi.single_eq_of_ne hw]
  change (∃ t : I, radialParameter M b (t, b) = x) ↔ x.val ∈ realization (radialSpoke v)
  rw [spoke_realization, ← faceSimplex_eq_convexHull]
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨s, _, hs⟩ := (radialParameter M b (t, b)).property
    rw [← faceSimplex_eq_convexHull] at hs
    refine ⟨hs.1, hs.2.1, ?_⟩
    rintro (_ | w) hw
    · exact (hw (by simp)).elim
    · exact off_edge t w (fun h => hw (by simp [h]))
  · intro hx
    have hz (w : V) (hw : w ≠ v) : x.val (Sum.inr w) = 0 := hx.2.2 _ (by simp [hw])
    have hsum : x.val (Sum.inl ()) + x.val (Sum.inr v) = 1 := by
      simpa only [Fintype.sum_sum_type, Fintype.sum_unique,
        Finset.sum_eq_single v (fun w _ hw => hz w hw)
          (fun h => (h (Finset.mem_univ _)).elim)] using hx.2.1
    let t : I := ⟨x.val (Sum.inr v), hx.1 _, by linarith [hx.1 (Sum.inl ())]⟩
    refine ⟨t, Subtype.ext (funext ?_)⟩
    rintro (_ | w)
    · rw [at_apex]
      change 1 - x.val (Sum.inr v) = x.val (Sum.inl ())
      linarith
    · by_cases hw : w = v
      · subst w
        exact at_vertex t
      · exact (off_edge t w hw).trans (hz w hw).symm

/-- The actual quotient of an ordinary cone on a marked finite boundary is
carried to the coned realization with the base and marked radius specified. -/
def markedRadialConeHomeomorph {v : V} (hv : ({v} : Finset V) ∈ M) :
    {e : Collapse {p : I × Space M | p.1 = 0} ≃ₜ Space (radialCell M) //
      (∀ x : Space M, e (collapseMap _ (1, x)) = (radialBoundaryInclusion M x).val) ∧
      (∀ x : Space (radialCell M),
        (∃ t : I, e (collapseMap _ (t, vertexAt M v hv)) = x) ↔
          x ∈ Subspace (radialCell M) (radialSpoke v))} :=
  ⟨(radialConeHomeomorph M (vertexAt M v hv)).val,
    (radialConeHomeomorph M (vertexAt M v hv)).property, radialParameter_spoke M hv⟩

variable {J : Type u} {W : J → Type u} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]

/-- Attach each coned boundary via the restriction of a continuous map on the
wedge. Its chosen vertex is the original wedge point of that summand. -/
def radialAttaching (L : ∀ i, PreAbstractSimplicialComplex (W i)) (v : ∀ i, W i)
    (hv : ∀ i, ({v i} : Finset (W i)) ∈ L i)
    (f : C(FamilyWedge (fun i => vertexAt (L i) (v i) (hv i)), Y)) :
    C((Σ i, Subspace (radialCell (L i)) (radialBoundary (L i))), Y) :=
  ContinuousMap.sigma fun i =>
    f.comp ((point _ i).comp (radialBoundaryProjection (L i)))

/-- The reduced mapping cone in the coned-cell model. Each ordinary cone is
attached along height one, and the radial interval over each marked vertex,
including the cone apex, goes to the common basepoint. -/
abbrev RadialReducedCone (L : ∀ i, PreAbstractSimplicialComplex (W i)) (v : ∀ i, W i)
    (hv : ∀ i, ({v i} : Finset (W i)) ∈ L i)
    (f : C(FamilyWedge (fun i => vertexAt (L i) (v i) (hv i)), Y)) :=
  Collapse (spokeSet (fun i => radialCell (L i)) (fun i => radialBoundary (L i))
    (fun i => radialSpoke (v i)) (radialAttaching L v hv f) (f (CompactWedgeFiniteFactor.base _)))

/-- For a wedge of finite boundary realizations with chosen vertices, the
canonical projection to the reduced coned-cell model is a based equivalence. The
construction also allows an empty family of cells and arbitrary pointed target. -/
def radialSpokeCollapse (L : ∀ i, PreAbstractSimplicialComplex (W i)) (v : ∀ i, W i)
    (hv : ∀ i, ({v i} : Finset (W i)) ∈ L i)
    (f : C(FamilyWedge (fun i => vertexAt (L i) (v i) (hv i)), Y)) :
    let K := fun i => radialCell (L i)
    let B := fun i => radialBoundary (L i)
    let S := fun i => radialSpoke (v i)
    let g := radialAttaching L v hv f
    let y := f (CompactWedgeFiniteFactor.base _)
    let x := attachmentBase (simplicialInclusion K B) g y
    {E : BasedEquivalence x (collapseMap (spokeSet K B S g y) x) //
      E.forward = collapseMap (spokeSet K B S g y)} := by
  dsimp only
  refine simplicialSpokeCollapse _ _ _ (fun i => radialBoundary_le (L i))
    (fun i => spoke_le (hv i)) (fun i => radialBoundaryInclusion (L i) (vertexAt _ _ (hv i)))
    (fun i => base_on_spoke (L i) (hv i)) (fun i => ?_) (fun i => spoke_overlap (L i) (hv i))
    (radialAttaching L v hv f) (f (CompactWedgeFiniteFactor.base _)) ?_
  · rw [spoke_realization]
    exact convex_convexHull _ _
  · intro i
    change f (point _ i (vertexAt (L i) (v i) (hv i))) = _
    exact congrArg f (point_base _ i)

end D5.S3.Geometry.Gluing.FiniteAttachmentHomotopy

/--
info: 'D5.S3.Geometry.Gluing.FiniteAttachmentHomotopy.radialSpokeCollapse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms D5.S3.Geometry.Gluing.FiniteAttachmentHomotopy.radialSpokeCollapse

/--
info: 'D5.S3.Geometry.Gluing.FiniteAttachmentHomotopy.markedRadialConeHomeomorph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms D5.S3.Geometry.Gluing.FiniteAttachmentHomotopy.markedRadialConeHomeomorph
