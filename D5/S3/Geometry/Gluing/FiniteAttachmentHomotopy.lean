/- GID: D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy
   generality: G
   mirror-B: D5/B/S3/Geometry/Gluing/FiniteAttachmentHomotopy
   mirror-E: none(waiver:finite-attachment-homotopy)
   anchors: [mathlib/module/Mathlib.Topology.Category.TopCat.Limits.Basic]
   utility: none
   digest: Homotopy invariance of attachments via the two ends of a cylinder pushout. -/

import D5.S3.Geometry.FiniteSubcomplexCylinder
import D5.S3.Geometry.FiniteSimplicialJoin
import D5.S3.Geometry.FiniteVertexCylinder
import D5.S3.Geometry.CompactWedgeFiniteFactor
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.Topology.Category.TopCat.Sphere
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.Equiv

/-! Homotopy invariance of topological attachments along finite simplicial pairs and disks. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Topology
open scoped ContinuousMap unitInterval

namespace D5.S3.Geometry.Gluing.FiniteAttachmentHomotopy

universe u

variable {A D Y Z : Type u}
variable [TopologicalSpace A] [TopologicalSpace D] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The attachment of a space along the given boundary map. -/
abbrev Attachment (j : C(A, D)) (f : C(A, Y)) : TopCat :=
  pushout (TopCat.ofHom f) (TopCat.ofHom j)

private abbrev base (j : C(A, D)) (f : C(A, Y)) : C(Y, Attachment j f) :=
  (pushout.inl (TopCat.ofHom f) (TopCat.ofHom j)).hom

private abbrev cell (j : C(A, D)) (f : C(A, Y)) : C(D, Attachment j f) :=
  (pushout.inr (TopCat.ofHom f) (TopCat.ofHom j)).hom

private theorem glue (j : C(A, D)) (f : C(A, Y)) (a : A) :
    base j f (f a) = cell j f (j a) :=
  congrArg (fun k : TopCat.of A ⟶ Attachment j f => k a) pushout.condition

private def descend (j : C(A, D)) (f : C(A, Y)) (b : C(Y, Z)) (d : C(D, Z))
    (agree : ∀ a, b (f a) = d (j a)) : C(Attachment j f, Z) :=
  (pushout.desc (TopCat.ofHom b) (TopCat.ofHom d) (TopCat.ext agree)).hom

@[simp] private theorem descend_base (j : C(A, D)) (f : C(A, Y))
    (b : C(Y, Z)) (d : C(D, Z)) (agree) (y : Y) :
    descend j f b d agree (base j f y) = b y :=
  congrArg (fun k : TopCat.of Y ⟶ TopCat.of Z => k y)
    (pushout.inl_desc (TopCat.ofHom b) (TopCat.ofHom d) (TopCat.ext agree))

@[simp] private theorem descend_cell (j : C(A, D)) (f : C(A, Y))
    (b : C(Y, Z)) (d : C(D, Z)) (agree) (x : D) :
    descend j f b d agree (cell j f x) = d x :=
  congrArg (fun k : TopCat.of D ⟶ TopCat.of Z => k x)
    (pushout.inr_desc (TopCat.ofHom b) (TopCat.ofHom d) (TopCat.ext agree))

private theorem attachment_ext (j : C(A, D)) (f : C(A, Y))
    {k l : C(Attachment j f, Z)}
    (hb : ∀ y, k (base j f y) = l (base j f y))
    (hd : ∀ x, k (cell j f x) = l (cell j f x)) : k = l := by
  have h : TopCat.ofHom k = TopCat.ofHom l :=
    pushout.hom_ext (TopCat.ext hb) (TopCat.ext hd)
  exact congrArg TopCat.Hom.hom h

private def atTime (t : I) : C(D, I × D) :=
  (ContinuousMap.const D t).prodMk (ContinuousMap.id D)

/-- The cylinder retraction moves the initial fraction of the height and
retains the remaining height. This changes neither the bottom nor the side. -/
private def deform (r : C(I × D, I × D)) : C(I × (I × D), I × D) := by
  let t : C(I × (I × D), I) := ContinuousMap.fst.comp ContinuousMap.snd
  let s : C(I × (I × D), I) := ContinuousMap.fst
  let step : C(I × (I × D), I × D) :=
    r.comp ((s * t).prodMk (ContinuousMap.snd.comp ContinuousMap.snd))
  let height : C(I × (I × D), I) :=
    ⟨fun z => ⟨min ((step z).1.val + (1 - (s z).val) * (t z).val) 1,
      le_min (add_nonneg (step z).1.2.1 (mul_nonneg (sub_nonneg.mpr (s z).2.2)
        (t z).2.1)) zero_le_one, min_le_right _ _⟩, by
      apply Continuous.subtype_mk
      exact (((continuous_subtype_val.comp (continuous_fst.comp step.continuous)).add
        ((continuous_const.sub (continuous_subtype_val.comp s.continuous)).mul
          (continuous_subtype_val.comp t.continuous))).min continuous_const)⟩
  exact height.prodMk (ContinuousMap.snd.comp step)

private theorem deform_apply (r : C(I × D, I × D)) (s t : I) (x : D) :
    deform r (s, t, x) =
      (⟨min ((r (s * t, x)).1.val + (1 - s.val) * t.val) 1,
        le_min (add_nonneg (r (s * t, x)).1.2.1 (mul_nonneg (sub_nonneg.mpr s.2.2)
          t.2.1)) zero_le_one, min_le_right _ _⟩, (r (s * t, x)).2) := rfl

private theorem deform_zero (r : C(I × D, I × D))
    (bottom : ∀ x, r (0, x) = (0, x)) (p : I × D) : deform r (0, p) = p := by
  obtain ⟨t, x⟩ := p
  rw [deform_apply, zero_mul, bottom]
  exact Prod.ext (Subtype.ext (by change min (0 + (1 - 0) * t.val) 1 = t.val
                                  simpa only [sub_zero, one_mul, zero_add] using
                                    min_eq_left t.2.2)) rfl

private theorem deform_one (r : C(I × D, I × D)) (p : I × D) :
    deform r (1, p) = r p := by
  obtain ⟨t, x⟩ := p
  rw [deform_apply, one_mul]
  refine Prod.ext (Subtype.ext ?_) rfl
  change min ((r (t, x)).1.val + (1 - 1) * t.val) 1 = (r (t, x)).1.val
  simpa only [sub_self, zero_mul, add_zero] using min_eq_left (r (t, x)).1.2.2

private theorem deform_side (j : C(A, D)) (r : C(I × D, I × D))
    (side : ∀ t a, r (t, j a) = (t, j a)) (s t : I) (a : A) :
    deform r (s, t, j a) = (t, j a) := by
  rw [deform_apply, side]
  refine Prod.ext (Subtype.ext ?_) rfl
  change min (s.val * t.val + (1 - s.val) * t.val) 1 = t.val
  rw [show s.val * t.val + (1 - s.val) * t.val = t.val by ring, min_eq_left t.2.2]

private theorem deform_bottom (r : C(I × D, I × D))
    (bottom : ∀ x, r (0, x) = (0, x)) (s : I) (x : D) :
    deform r (s, 0, x) = (0, x) := by
  rw [deform_apply, mul_zero, bottom]
  exact Prod.ext (Subtype.ext (by change min (0 + (1 - s.val) * 0) 1 = 0
                                  simp)) rfl

private abbrev cylinderInclusion (j : C(A, D)) : C(I × A, I × D) :=
  (ContinuousMap.id I).prodMap j

private def reparametrize (e : I ≃ₜ I) : C(I × D, I × D) :=
  (⟨e, e.continuous⟩ : C(I, I)).prodMap (ContinuousMap.id D)

private def slide (r : C(I × D, I × D)) (e : I ≃ₜ I) : C(I × (I × D), I × D) :=
  (reparametrize e).comp
    ((deform r).comp ((ContinuousMap.id I).prodMap (reparametrize e.symm)))

private theorem slide_zero (r : C(I × D, I × D))
    (bottom : ∀ x, r (0, x) = (0, x)) (e : I ≃ₜ I) (p : I × D) :
    slide r e (0, p) = p := by
  change reparametrize e (deform r (0, reparametrize e.symm p)) = p
  rw [deform_zero r bottom]
  exact Prod.ext (e.apply_symm_apply _) rfl

private theorem slide_side (j : C(A, D)) (r : C(I × D, I × D))
    (side : ∀ t a, r (t, j a) = (t, j a)) (e : I ≃ₜ I) (s t : I) (a : A) :
    slide r e (s, t, j a) = (t, j a) := by
  change reparametrize e (deform r (s, e.symm t, j a)) = (t, j a)
  rw [deform_side j r side]
  exact Prod.ext (e.apply_symm_apply _) rfl

/-- The cylinder pushout is homotopy equivalent to an endpoint pushout.
The map out of the cylinder uses an extension of the attaching homotopy
evaluated on the retract. -/
private def endpointEquiv (j : C(A, D)) (f : C(A, Y)) (H : C(I × A, Y))
    (e : I ≃ₜ I) (endpoint : ∀ a, H (e 0, a) = f a)
    (r : C(I × D, I × D))
    (bottom : ∀ x, r (0, x) = (0, x))
    (side : ∀ t a, r (t, j a) = (t, j a))
    (range : ∀ p, (r p).1 = 0 ∨ ∃ a, (r p).2 = j a)
    (F : C(I × D, Attachment j f)) (Fbottom : ∀ x, F (0, x) = cell j f x)
    (Fside : ∀ t a, F (t, j a) = base j f (H (e t, a))) :
    (Attachment j f : Type u) ≃ₕ (Attachment (cylinderInclusion j) H : Type u) := by
  let c := cylinderInclusion j
  let enter : C(Attachment j f, Attachment c H) :=
    descend j f (base c H) ((cell c H).comp (atTime (e 0))) fun a => by
      change base c H (f a) = cell c H (e 0, j a)
      rw [← endpoint a]
      exact glue c H (e 0, a)
  let back : C(Attachment c H, Attachment j f) :=
    descend c H (base j f) (F.comp (r.comp (reparametrize e.symm))) fun p => by
      obtain ⟨t, a⟩ := p
      change base j f (H (t, a)) = F (r (e.symm t, j a))
      rw [side, Fside, e.apply_symm_apply]
  have left : back.comp enter = ContinuousMap.id (Attachment j f) := by
    apply attachment_ext j f
    · intro y
      change back (enter (base j f y)) = base j f y
      simp [enter, back]
    · intro x
      change back (enter (cell j f x)) = cell j f x
      simp only [enter, back, descend_cell, ContinuousMap.comp_apply]
      change F (r (e.symm (e 0), x)) = cell j f x
      rw [e.symm_apply_apply, bottom, Fbottom]
  -- Descend with target C(I, cylinder pushout) so the resulting map is
  -- jointly continuous in the point and time.
  let curriedMotion : C(Attachment c H, C(I, Attachment c H)) :=
    descend c H (ContinuousMap.curry ((base c H).comp ContinuousMap.fst))
      (ContinuousMap.curry ((cell c H).comp ((slide r e).comp ContinuousMap.prodSwap)))
      (by
        rintro ⟨t, a⟩
        ext s
        change base c H (H (t, a)) = cell c H (slide r e (s, t, j a))
        rw [slide_side j r side]
        exact glue c H (t, a))
  let motion : C(I × Attachment c H, Attachment c H) :=
    curriedMotion.uncurry.comp ContinuousMap.prodSwap
  have motionBase (s : I) (y : Y) : motion (s, base c H y) = base c H y := by
    change curriedMotion (base c H y) s = _
    simp only [curriedMotion, descend_base, ContinuousMap.curry_apply, ContinuousMap.comp_apply]
    rfl
  have motionCell (s : I) (p : I × D) :
      motion (s, cell c H p) = cell c H (slide r e (s, p)) := by
    change curriedMotion (cell c H p) s = _
    simp only [curriedMotion, descend_cell, ContinuousMap.curry_apply, ContinuousMap.comp_apply]
    rfl
  have right : (ContinuousMap.id (Attachment c H)).Homotopic (enter.comp back) := by
    refine ⟨{ toContinuousMap := motion, map_zero_left := ?_, map_one_left := ?_ }⟩
    · have h : motion.comp (atTime 0) = ContinuousMap.id (Attachment c H) := by
        apply attachment_ext c H
        · exact motionBase 0
        · intro p
          change motion (0, cell c H p) = cell c H p
          rw [motionCell, slide_zero r bottom]
      exact fun z => DFunLike.congr_fun h z
    · have h : motion.comp (atTime 1) = enter.comp back := by
        apply attachment_ext c H
        · intro y
          change motion (1, base c H y) = enter (back (base c H y))
          rw [motionBase]
          simp [enter, back]
        · intro p
          change motion (1, cell c H p) = enter (back (cell c H p))
          rw [motionCell]
          simp only [back, descend_cell, ContinuousMap.comp_apply]
          change cell c H (reparametrize e (deform r (1, reparametrize e.symm p))) =
            enter (F (r (reparametrize e.symm p)))
          rw [deform_one]
          have hq := range (reparametrize e.symm p)
          generalize r (reparametrize e.symm p) = q at hq ⊢
          obtain ⟨t, x⟩ := q
          rcases hq with ht | ⟨a, ha⟩
          · change t = 0 at ht
            subst t
            rw [Fbottom]
            simp [enter, reparametrize, atTime]
          · change x = j a at ha
            subst x
            rw [Fside]
            simp only [enter, descend_base]
            exact (glue c H (e t, a)).symm
      exact fun z => DFunLike.congr_fun h z
  exact ⟨enter, back, left ▸ ContinuousMap.Homotopic.refl _, right.symm⟩

private def attachCongr (j : C(A, D)) (f g : C(A, Y)) (h : f.Homotopy g)
    (r : C(I × D, I × D))
    (bottom : ∀ x, r (0, x) = (0, x))
    (side : ∀ t a, r (t, j a) = (t, j a))
    (range : ∀ p, (r p).1 = 0 ∨ ∃ a, (r p).2 = j a)
    (extend : ∀ {W : Type u} [TopologicalSpace W] (b : C(D, W)) (k : C(I × A, W)),
      (∀ a, k (0, a) = b (j a)) →
      ∃ F : C(I × D, W), (∀ x, F (0, x) = b x) ∧ ∀ t a, F (t, j a) = k (t, a)) :
    (Attachment j f : Type u) ≃ₕ (Attachment j g : Type u) := by
  let H := h.toContinuousMap
  let equivalence (k : C(A, Y)) (e : I ≃ₜ I) (endpoint : ∀ a, H (e 0, a) = k a) :
      (Attachment j k : Type u) ≃ₕ (Attachment (cylinderInclusion j) H : Type u) := by
    let boundary : C(I × A, Attachment j k) := (base j k).comp (H.comp (reparametrize e))
    have agrees (a : A) : boundary (0, a) = cell j k (j a) := by
      change base j k (H (e 0, a)) = cell j k (j a)
      rw [endpoint]
      exact glue j k a
    let F := (extend (cell j k) boundary agrees).choose
    have spec := (extend (cell j k) boundary agrees).choose_spec
    exact endpointEquiv j k H e endpoint r bottom side range F spec.1 spec.2
  exact (equivalence f (Homeomorph.refl I) h.map_zero_left).trans
    (equivalence g unitInterval.symmHomeomorph (fun a => by
      change h (unitInterval.symm 0, a) = g a
      rw [unitInterval.symm_zero]
      exact h.map_one_left a)).symm

private def byCell {J : Type u} {X : J → Type u} [∀ i, TopologicalSpace (X i)]
    (F : ∀ i, C(I × X i, Y)) : C(I × (Σ i, X i), Y) :=
  (ContinuousMap.sigma fun i => (F i).comp ContinuousMap.prodSwap).comp
    ((⟨_, Homeomorph.sigmaProdDistrib.continuous⟩ :
      C((Σ i, X i) × I, Σ i, X i × I)).comp ContinuousMap.prodSwap)

section Simplicial

open FiniteConeCollapse
open FiniteSubcomplexCylinder (Space Subspace)

variable {J : Type u} {V : J → Type u} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (K L : ∀ i, PreAbstractSimplicialComplex (V i))

/-- The disjoint union of the original simplicial subspace inclusions. -/
def simplicialInclusion : C((Σ i, Subspace (K i) (L i)), Σ i, Space (K i)) :=
  ContinuousMap.sigma fun i => (ContinuousMap.sigmaMk i).comp ⟨Subtype.val, continuous_subtype_val⟩

/-- Simultaneous attachments along finite simplicial pairs are invariant under
homotopy of the attaching map. Each pair uses its original coordinate realization. -/
def simplicialAttachCongr (hLK : ∀ i, L i ≤ K i)
    (f g : C((Σ i, Subspace (K i) (L i)), Y)) (h : f.Homotopic g) :
    (Attachment (simplicialInclusion K L) f : Type u) ≃ₕ
      (Attachment (simplicialInclusion K L) g : Type u) := by
  let r₀ (i : J) := FiniteSubcomplexCylinder.retraction (K i) (L i) (hLK i)
  let r : C(I × (Σ i, Space (K i)), I × (Σ i, Space (K i))) :=
    byCell fun i =>
      ((ContinuousMap.id I).prodMap (ContinuousMap.sigmaMk i)).comp
        (ContinuousMap.prodSwap.comp ((⟨Subtype.val, continuous_subtype_val⟩ :
          C(FiniteSubcomplexCylinder.Cylinder (K i) (L i), Space (K i) × I)).comp
          ((r₀ i).comp ContinuousMap.prodSwap)))
  have r_apply (t : I) (i : J) (x : Space (K i)) :
      r (t, ⟨i, x⟩) = ((r₀ i (x, t)).val.2, ⟨i, (r₀ i (x, t)).val.1⟩) := rfl
  refine attachCongr (simplicialInclusion K L) f g h.some r ?_ ?_ ?_ ?_
  · rintro ⟨i, x⟩
    rw [r_apply, FiniteSubcomplexCylinder.retraction_fixed (K i) (L i) (hLK i) _ (Or.inl rfl)]
  · rintro t ⟨i, x⟩
    change r (t, ⟨i, x.val⟩) = (t, ⟨i, x.val⟩)
    rw [r_apply, FiniteSubcomplexCylinder.retraction_fixed (K i) (L i) (hLK i)
      (x.val, t) (Or.inr x.2)]
  · rintro ⟨t, i, x⟩
    rw [r_apply]
    rcases (r₀ i (x, t)).property with ht | hx
    · exact Or.inl ht
    · exact Or.inr ⟨⟨i, ⟨(r₀ i (x, t)).val.1, hx⟩⟩, rfl⟩
  · intro W _ b k agrees
    have extensions (i : J) :
        ∃ F : C(I × Space (K i), W), (∀ x, F (0, x) = b ⟨i, x⟩) ∧
          ∀ (t : I) (a : Subspace (K i) (L i)), F (t, a.val) = k (t, ⟨i, a⟩) :=
      FiniteSubcomplexCylinder.homotopy_extension (K i) (L i)
        (b.comp (ContinuousMap.sigmaMk (X := fun i => Space (K i)) i))
        (k.comp ((ContinuousMap.id I).prodMap
          (ContinuousMap.sigmaMk (X := fun i => Subspace (K i) (L i)) i)))
        (hLK i) (fun a => agrees ⟨i, a⟩)
    refine ⟨byCell (fun i => (extensions i).choose), ?_, ?_⟩
    · rintro ⟨i, x⟩
      exact (extensions i).choose_spec.1 x
    · rintro t ⟨i, a⟩
      exact (extensions i).choose_spec.2 t a

open FiniteConeUnionWedge (Collapse collapseMap subsetSetoid realization_closed)
open SingletonRetractionBasedInverse (BasedEquivalence)

/-- The basepoint and the images of the selected spoke subcomplexes in the attachment. -/
def spokeSet (S : ∀ i, PreAbstractSimplicialComplex (V i))
    (f : C((Σ i, Subspace (K i) (L i)), Y)) (y : Y) :
    Set (Attachment (simplicialInclusion K L) f) :=
  {base (simplicialInclusion K L) f y} ∪
    range (fun a : Σ i, Subspace (K i) (S i) =>
      cell (simplicialInclusion K L) f ⟨a.1, a.2.val⟩)

private def collapseFromHomotopy {X : Type u} [TopologicalSpace X]
    (S : Set X) (x₀ : X) (hx₀ : x₀ ∈ S) (F : C(I × X, X))
    (h₀ : ∀ x, F (0, x) = x) (h₁ : ∀ x ∈ S, F (1, x) = x₀)
    (hstay : ∀ t x, x ∈ S → F (t, x) ∈ S)
    (hfix : ∀ t, F (t, x₀) = x₀) :
    {E : BasedEquivalence x₀ (collapseMap S x₀) // E.forward = collapseMap S} := by
  let q := collapseMap S
  have endpoint (x y : X) (h : (subsetSetoid S).r x y) : F (1, x) = F (1, y) := by
    rcases h with rfl | ⟨hx, hy⟩
    · rfl
    · rw [h₁ x hx, h₁ y hy]
  let g : C(Collapse S, X) :=
    ⟨Quotient.lift (fun x => F (1, x)) endpoint,
      (F.continuous.comp (continuous_const.prodMk continuous_id)).quotient_lift endpoint⟩
  have respects (t : I) (x y : X) (h : (subsetSetoid S).r x y) :
      q (F (t, x)) = q (F (t, y)) := by
    rcases h with rfl | ⟨hx, hy⟩
    · rfl
    · exact Quotient.sound (Or.inr ⟨hstay t x hx, hstay t y hy⟩)
  let D : I → Collapse S → Collapse S := fun t =>
    Quotient.lift (fun x => q (F (t, x))) (respects t)
  have hD : Continuous (fun p : I × Collapse S => D p.1 p.2) :=
    isQuotientMap_quotient_mk'.continuous_lift_prod_right (q.continuous.comp F.continuous)
  let left : (ContinuousMap.id X).HomotopyRel (g.comp q) {x₀} :=
    { toHomotopy := ⟨F, h₀, fun _ => rfl⟩
      prop' := by
        intro t x hx
        obtain rfl := mem_singleton_iff.mp hx
        exact hfix t }
  let right : (ContinuousMap.id (Collapse S)).HomotopyRel (q.comp g) {q x₀} :=
    { toFun := fun p => D p.1 p.2
      continuous_toFun := hD
      map_zero_left := by
        intro z
        obtain ⟨x, rfl⟩ := Quotient.mk_surjective z
        exact congrArg q (h₀ x)
      map_one_left := by
        intro z
        obtain ⟨x, rfl⟩ := Quotient.mk_surjective z
        rfl
      prop' := by
        intro t z hz
        obtain rfl := mem_singleton_iff.mp hz
        exact congrArg q (hfix t) }
  exact ⟨⟨q, g, rfl, h₁ x₀ hx₀, left.symm, right.symm⟩, rfl⟩

private theorem spokeMotion {V : Type u} [Finite V] [DecidableEq V]
    {K L S : PreAbstractSimplicialComplex V} (b : Subspace K L)
    (hb : b.val ∈ Subspace K S) (hconv : Convex ℝ (realization S))
    (hinter : ∀ x : Space K, x ∈ Subspace K L → x ∈ Subspace K S → x = b.val)
    (hLK : L ≤ K) (hSK : S ≤ K) :
    ∃ F : C(I × Space K, Space K), (∀ x, F (0, x) = x) ∧
      (∀ t (x : Subspace K L), F (t, x.val) = x.val) ∧
      (∀ t (x : Subspace K S), F (t, x.val) ∈ Subspace K S) ∧
      ∀ x : Subspace K S, F (1, x.val) = b.val := by
  classical
  let _ := Fintype.ofFinite V
  let P := I × Subspace K (L ⊔ S)
  let onBoundary : Set P := {p | p.2.val ∈ Subspace K L}
  let onSpoke : Set P := {p | p.2.val ∈ Subspace K S}
  let coord (p : P) : V → ℝ := p.2.val.val
  let slide (p : P) : V → ℝ :=
    (1 - (p.1 : ℝ)) • coord p + (p.1 : ℝ) • b.val.val
  have slide_mem (p : P) (hp : p ∈ onSpoke) : slide p ∈ realization S :=
    hconv hp hb (sub_nonneg.mpr p.1.2.2) p.1.2.1 (sub_add_cancel _ _)
  have slide_fixed (p : P) (h : p.2.val = b.val) : slide p = coord p := by
    funext v
    change (1 - (p.1 : ℝ)) * p.2.val.val v + (p.1 : ℝ) * b.val.val v = p.2.val.val v
    rw [h]
    ring
  let paste (p : P) : V → ℝ := if p ∈ onSpoke then slide p else coord p
  have paste_boundary (p : P) (hp : p ∈ onBoundary) : paste p = coord p := by
    dsimp only [paste]
    split_ifs with hs
    · exact slide_fixed p (hinter _ hp hs)
    · rfl
  have paste_spoke (p : P) (hp : p ∈ onSpoke) : paste p = slide p := ite_eq_left hp
  have cover : onBoundary ∪ onSpoke = univ := by
    apply Set.eq_univ_of_forall
    intro p
    obtain ⟨s, hs, hx⟩ := p.2.property
    rcases hs with hs | hs
    · exact Or.inl ⟨s, hs, hx⟩
    · exact Or.inr ⟨s, hs, hx⟩
  have hc : Continuous coord :=
    (continuous_subtype_val.comp continuous_subtype_val).comp continuous_snd
  have hs : Continuous slide :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul hc).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  have hcont : Continuous paste := by
    rw [← continuousOn_univ, ← cover]
    exact (hc.continuousOn.congr paste_boundary).union_of_isClosed
      (hs.continuousOn.congr paste_spoke) ((realization_closed L).preimage hc)
      ((realization_closed S).preimage hc)
  have hmem (p : P) : paste p ∈ realization K := by
    by_cases hp : p ∈ onSpoke
    · rw [paste_spoke p hp]
      obtain ⟨s, hs, hx⟩ := slide_mem p hp
      exact ⟨s, hSK hs, hx⟩
    · simpa only [paste, ite_eq_right hp] using p.2.val.property
  let side : C(P, Space K) := ⟨fun p => ⟨paste p, hmem p⟩, hcont.subtype_mk _⟩
  have side_zero (a : Subspace K (L ⊔ S)) : side (0, a) = a.val := by
    apply Subtype.ext
    change paste (0, a) = a.val.val
    by_cases hp : (0, a) ∈ onSpoke
    · rw [paste_spoke _ hp]
      change (1 - (0 : ℝ)) • a.val.val + (0 : ℝ) • b.val.val = a.val.val
      simp
    · exact ite_eq_right hp
  obtain ⟨F, Fzero, Fside⟩ := FiniteSubcomplexCylinder.homotopy_extension K (L ⊔ S)
    (ContinuousMap.id _) side (sup_le hLK hSK) side_zero
  refine ⟨F, Fzero, ?_, ?_, ?_⟩
  · intro t x
    let a : Subspace K (L ⊔ S) := ⟨x.val, by
      obtain ⟨s, hs, hx⟩ := x.property
      exact ⟨s, Or.inl hs, hx⟩⟩
    rw [show x.val = a.val from rfl, Fside]
    exact Subtype.ext (paste_boundary (t, a) x.property)
  · intro t x
    let a : Subspace K (L ⊔ S) := ⟨x.val, by
      obtain ⟨s, hs, hx⟩ := x.property
      exact ⟨s, Or.inr hs, hx⟩⟩
    rw [show x.val = a.val from rfl, Fside]
    change paste (t, a) ∈ realization S
    rw [paste_spoke (t, a) x.property]
    exact slide_mem (t, a) x.property
  · intro x
    let a : Subspace K (L ⊔ S) := ⟨x.val, by
      obtain ⟨s, hs, hx⟩ := x.property
      exact ⟨s, Or.inr hs, hx⟩⟩
    rw [show x.val = a.val from rfl, Fside]
    apply Subtype.ext
    change paste (1, a) = b.val.val
    rw [paste_spoke (1, a) x.property]
    change (1 - (1 : ℝ)) • x.val.val + (1 : ℝ) • b.val.val = b.val.val
    simp

/-- Collapse all spokes by the canonical quotient map, with both inverse
homotopies fixing the common basepoint. Each spoke is a convex subcomplex
that meets the attaching boundary only at its marked point. -/
def simplicialSpokeCollapse (S : ∀ i, PreAbstractSimplicialComplex (V i))
    (hLK : ∀ i, L i ≤ K i) (hSK : ∀ i, S i ≤ K i)
    (b : ∀ i, Subspace (K i) (L i)) (hb : ∀ i, (b i).val ∈ Subspace (K i) (S i))
    (hconv : ∀ i, Convex ℝ (realization (S i)))
    (hinter : ∀ i (x : Space (K i)), x ∈ Subspace (K i) (L i) →
      x ∈ Subspace (K i) (S i) → x = (b i).val)
    (f : C((Σ i, Subspace (K i) (L i)), Y)) (y : Y) (hf : ∀ i, f ⟨i, b i⟩ = y) :
    {E : BasedEquivalence (base (simplicialInclusion K L) f y)
        (collapseMap (spokeSet K L S f y) (base (simplicialInclusion K L) f y)) //
      E.forward = collapseMap (spokeSet K L S f y)} := by
  let j := simplicialInclusion K L
  let X := Attachment j f
  let x₀ := base j f y
  let C := spokeSet K L S f y
  let extensions (i : J) := spokeMotion (b i) (hb i) (hconv i) (hinter i) (hLK i) (hSK i)
  let F (i : J) := (extensions i).choose
  have hF (i : J) := (extensions i).choose_spec
  let cells : C(I × (Σ i, Space (K i)), X) :=
    byCell fun i => (cell j f).comp ((ContinuousMap.sigmaMk i).comp (F i))
  have cells_apply (t : I) (i : J) (x : Space (K i)) :
      cells (t, ⟨i, x⟩) = cell j f ⟨i, F i (t, x)⟩ := rfl
  let paths : C(X, C(I, X)) :=
    descend j f (ContinuousMap.curry ((base j f).comp ContinuousMap.fst))
      (ContinuousMap.curry (cells.comp ContinuousMap.prodSwap)) (by
        rintro ⟨i, a⟩
        ext t
        change base j f (f ⟨i, a⟩) = cells (t, ⟨i, a.val⟩)
        rw [cells_apply, (hF i).2.1 t a]
        exact glue j f ⟨i, a⟩)
  let H : C(I × X, X) := paths.uncurry.comp ContinuousMap.prodSwap
  have onBase (t : I) (z : Y) : H (t, base j f z) = base j f z := by
    change paths (base j f z) t = base j f z
    exact congrArg (fun p : C(I, X) => p t) (descend_base j f _ _ _ z)
  have onCell (t : I) (i : J) (z : Space (K i)) :
      H (t, cell j f ⟨i, z⟩) = cell j f ⟨i, F i (t, z)⟩ := by
    change paths (cell j f ⟨i, z⟩) t = _
    exact (congrArg (fun p : C(I, X) => p t) (descend_cell j f _ _ _ ⟨i, z⟩)).trans
      (cells_apply t i z)
  refine collapseFromHomotopy C x₀ (Or.inl rfl) H ?_ ?_ ?_ (fun t => onBase t y)
  · have h : H.comp (atTime 0) = ContinuousMap.id X := by
      apply attachment_ext j f (onBase 0)
      rintro ⟨i, z⟩
      change H (0, cell j f ⟨i, z⟩) = cell j f ⟨i, z⟩
      rw [onCell, (hF i).1]
    exact fun z => DFunLike.congr_fun h z
  · intro z hz
    rcases hz with hz | ⟨⟨i, a⟩, rfl⟩
    · obtain rfl : z = x₀ := hz
      exact onBase 1 y
    · change H (1, cell j f ⟨i, a.val⟩) = x₀
      rw [onCell, (hF i).2.2.2 a]
      exact (glue j f ⟨i, b i⟩).symm.trans (congrArg (base j f) (hf i))
  · intro t z hz
    rcases hz with hz | ⟨⟨i, a⟩, rfl⟩
    · obtain rfl : z = x₀ := hz
      exact Or.inl (onBase t y)
    · change H (t, cell j f ⟨i, a.val⟩) ∈ C
      rw [onCell]
      exact Or.inr ⟨⟨i, ⟨F i (t, a.val), (hF i).2.2.1 t a⟩⟩, rfl⟩

end Simplicial

section Radial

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

private def radialBoundaryProjection :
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
    let x := base (simplicialInclusion K B) g y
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

end Radial

section Disk

private abbrev Disk (n : ℕ) := (TopCat.disk.{u} n : Type u)
private abbrev Sphere (n : ℕ) := (TopCat.diskBoundary.{u} n : Type u)

private def diskPoint {n : ℕ} (x : Disk.{u} n) : EuclideanSpace ℝ (Fin n) :=
  x.down.val

private theorem diskPoint_continuous (n : ℕ) : Continuous (@diskPoint n) :=
  continuous_subtype_val.comp continuous_uliftDown

private theorem diskPoint_norm {n : ℕ} (x : Disk.{u} n) : ‖diskPoint x‖ ≤ 1 := by
  rw [← dist_zero_right]
  exact x.down.property

private def diskDenominator {n : ℕ} (p : I × Disk.{u} n) : ℝ :=
  max ‖diskPoint p.2‖ (1 - p.1.val / 2)

private theorem diskDenominator_pos {n : ℕ} (p : I × Disk.{u} n) :
    0 < diskDenominator p :=
  (show 0 < 1 - p.1.val / 2 by linarith [p.1.2.2]).trans_le (le_max_right _ _)

private theorem diskDenominator_le_one {n : ℕ} (p : I × Disk.{u} n) :
    diskDenominator p ≤ 1 :=
  max_le (diskPoint_norm p.2) (by linarith [p.1.2.1])

private theorem diskDenominator_continuous (n : ℕ) : Continuous (@diskDenominator n) :=
  ((diskPoint_continuous n).comp continuous_snd).norm.max
    (continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 2))

private def diskSpatial {n : ℕ} (p : I × Disk.{u} n) : EuclideanSpace ℝ (Fin n) :=
  (diskDenominator p)⁻¹ • diskPoint p.2

private theorem diskSpatial_norm {n : ℕ} (p : I × Disk.{u} n) :
    ‖diskSpatial p‖ = ‖diskPoint p.2‖ / diskDenominator p := by
  rw [diskSpatial, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr
    (diskDenominator_pos p)), div_eq_mul_inv, mul_comm]

private def diskHeight {n : ℕ} (p : I × Disk.{u} n) : ℝ :=
  2 - (2 - p.1.val) / diskDenominator p

/-- Radial projection away from the point at height two above the disk centre. -/
private def diskRetraction (n : ℕ) : C(I × Disk.{u} n, I × Disk.{u} n) := by
  have hheight (p : I × Disk.{u} n) : diskHeight p ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · apply sub_nonneg.mpr
      apply (div_le_iff₀ (diskDenominator_pos p)).mpr
      have h := le_max_right ‖diskPoint p.2‖ (1 - p.1.val / 2)
      change 2 - p.1.val ≤ 2 * diskDenominator p
      linarith [show 1 - p.1.val / 2 ≤ diskDenominator p from h]
    · change 2 - (2 - p.1.val) / diskDenominator p ≤ 1
      have h := (le_div_iff₀ (diskDenominator_pos p)).mpr
        (show 1 * diskDenominator p ≤ 2 - p.1.val by
          linarith [diskDenominator_le_one p, p.1.2.2])
      linarith
  have hspatial (p : I × Disk.{u} n) :
      diskSpatial p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, diskSpatial_norm]
    exact (div_le_one (diskDenominator_pos p)).mpr (le_max_left _ _)
  refine ⟨fun p => (⟨diskHeight p, hheight p⟩, ULift.up ⟨diskSpatial p, hspatial p⟩), ?_⟩
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    exact continuous_const.sub ((continuous_const.sub
      (continuous_subtype_val.comp continuous_fst)).div (diskDenominator_continuous n)
      (fun p => (diskDenominator_pos p).ne'))
  · apply continuous_uliftUp.comp
    exact (((diskDenominator_continuous n).inv₀
      (fun p => (diskDenominator_pos p).ne')).smul
      ((diskPoint_continuous n).comp continuous_snd)).subtype_mk _

private abbrev diskBoundary (n : ℕ) : C(Sphere.{u} n, Disk.{u} n) :=
  (TopCat.diskBoundaryInclusion n).hom

private theorem diskBoundary_norm {n : ℕ} (a : Sphere.{u} n) : ‖diskPoint (diskBoundary n a)‖ = 1 := by
  change ‖a.down.val‖ = 1
  rw [← dist_zero_right]
  exact a.down.property

private theorem diskRetraction_fixed {n : ℕ} (p : I × Disk.{u} n)
    (hd : diskDenominator p = 1) : diskRetraction n p = p := by
  refine Prod.ext (Subtype.ext ?_) (ULift.ext (Subtype.ext ?_))
  · change diskHeight p = p.1.val
    simp [diskHeight, hd]
  · change diskSpatial p = diskPoint p.2
    simp [diskSpatial, hd]

private theorem diskRetraction_bottom {n : ℕ} (x : Disk.{u} n) :
    diskRetraction n (0, x) = (0, x) := by
  apply diskRetraction_fixed
  change max ‖diskPoint x‖ (1 - (0 : ℝ) / 2) = 1
  simpa using max_eq_right (diskPoint_norm x)

private theorem diskRetraction_side {n : ℕ} (t : I) (a : Sphere.{u} n) :
    diskRetraction n (t, diskBoundary n a) = (t, diskBoundary n a) := by
  apply diskRetraction_fixed
  change max ‖diskPoint (diskBoundary n a)‖ (1 - t.val / 2) = 1
  rw [diskBoundary_norm, max_eq_left (by linarith [t.2.1])]

private theorem diskRetraction_range {n : ℕ} (p : I × Disk.{u} n) :
    (diskRetraction n p).1 = 0 ∨ ∃ a, (diskRetraction n p).2 = diskBoundary n a := by
  rcases le_total ‖diskPoint p.2‖ (1 - p.1.val / 2) with h | h
  · left
    apply Subtype.ext
    change diskHeight p = 0
    have hd : diskDenominator p = 1 - p.1.val / 2 := max_eq_right h
    unfold diskHeight
    rw [sub_eq_zero, eq_comm, div_eq_iff (diskDenominator_pos p).ne', hd]
    ring
  · right
    have hx : ‖diskSpatial p‖ = 1 := by
      rw [diskSpatial_norm, ← show diskDenominator p = ‖diskPoint p.2‖ from max_eq_left h,
        div_self (diskDenominator_pos p).ne']
    exact ⟨ULift.up ⟨diskSpatial p, by simpa [Metric.mem_sphere, dist_zero_right] using hx⟩,
      rfl⟩

private theorem diskExtension {n : ℕ} (b : C(Disk.{u} n, Y)) (k : C(I × Sphere.{u} n, Y))
    (agrees : ∀ a, k (0, a) = b (diskBoundary n a)) :
    ∃ F : C(I × Disk.{u} n, Y), (∀ x, F (0, x) = b x) ∧
      ∀ t a, F (t, diskBoundary n a) = k (t, a) := by
  classical
  let Cyl : Set (I × Disk.{u} n) := {p | p.1 = 0 ∨ ‖diskPoint p.2‖ = 1}
  let diskToSphere (x : Disk.{u} n) (hx : ‖diskPoint x‖ = 1) : Sphere.{u} n :=
    ULift.up ⟨diskPoint x, by rwa [Metric.mem_sphere, dist_zero_right]⟩
  have diskBack (x : Disk.{u} n) (hx : ‖diskPoint x‖ = 1) :
      diskBoundary n (diskToSphere x hx) = x := rfl
  have sphereBack (a : Sphere.{u} n) :
      diskToSphere (diskBoundary n a) (diskBoundary_norm a) = a := rfl
  let paste (p : Cyl) : Y := if hx : ‖diskPoint p.val.2‖ = 1 then
    k (p.val.1, diskToSphere p.val.2 hx) else b p.val.2
  have onBottom (p : Cyl) (hp : p.val.1 = 0) : paste p = b p.val.2 := by
    dsimp only [paste]
    split_ifs with hx
    · rw [hp, agrees, diskBack _ hx]
    · rfl
  let Bot : Set Cyl := {p | p.val.1 = 0}
  let Side : Set Cyl := {p | ‖diskPoint p.val.2‖ = 1}
  have hBot : IsClosed Bot :=
    isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
  have hSide : IsClosed Side :=
    isClosed_eq ((diskPoint_continuous n).comp (continuous_snd.comp continuous_subtype_val)).norm
      continuous_const
  have cover : Bot ∪ Side = univ := Set.eq_univ_of_forall fun p => p.property
  have cBot : ContinuousOn paste Bot := by
    exact (b.continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousOn.congr
      onBottom
  have cSide : ContinuousOn paste Side := by
    rw [continuousOn_iff_continuous_domRestrict]
    let lift (p : Side) : I × Sphere.{u} n :=
      (p.val.val.1, diskToSphere p.val.val.2 p.property)
    have proj : Continuous (fun p : Side => p.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    have cLift : Continuous lift :=
      (continuous_fst.comp proj).prodMk (continuous_uliftUp.comp
        (((diskPoint_continuous n).comp (continuous_snd.comp proj)).subtype_mk _))
    apply (k.continuous.comp cLift).congr
    intro p
    change k (lift p) = paste p.val
    have hp : ‖diskPoint p.val.val.2‖ = 1 := p.property
    rw [show paste p.val = k (lift p) by exact dite_eq_left hp]
  have cPaste : Continuous paste := by
    rw [← continuousOn_univ, ← cover]
    exact cBot.union_of_isClosed cSide hBot hSide
  have rmem (p : I × Disk.{u} n) : diskRetraction n p ∈ Cyl := by
    rcases diskRetraction_range p with ht | ⟨a, ha⟩
    · exact Or.inl ht
    · exact Or.inr (ha ▸ diskBoundary_norm a)
  let F : C(I × Disk.{u} n, Y) :=
    ⟨paste ∘ fun p => ⟨diskRetraction n p, rmem p⟩,
      cPaste.comp ((diskRetraction n).continuous.subtype_mk _)⟩
  refine ⟨F, ?_, ?_⟩
  · intro x
    exact (onBottom ⟨diskRetraction n (0, x), rmem (0, x)⟩
      (congrArg Prod.fst (diskRetraction_bottom x))).trans
      (congrArg (fun p => b p.2) (diskRetraction_bottom x))
  · intro t a
    have hr : (⟨diskRetraction n (t, diskBoundary n a), rmem (t, diskBoundary n a)⟩ : Cyl) =
        ⟨(t, diskBoundary n a), Or.inr (diskBoundary_norm a)⟩ :=
      Subtype.ext (diskRetraction_side t a)
    change paste ⟨_, _⟩ = _
    rw [hr]
    simp only [paste, dite_eq_left (diskBoundary_norm a), sphereBack]

variable {J : Type u}

/-- The coproduct of the ordinary disk-boundary inclusions. -/
def diskInclusion (n : ℕ) :
    C((Σ _ : J, TopCat.diskBoundary.{u} n), Σ _ : J, TopCat.disk.{u} n) :=
  ContinuousMap.sigma fun i => (ContinuousMap.sigmaMk i).comp (diskBoundary n)

/-- Homotopic simultaneous attaching maps for ordinary disks give equivalent
pushouts. This applies in particular to a finite family of three-cells. -/
def diskAttachCongr (n : ℕ) (f g : C((Σ _ : J, TopCat.diskBoundary.{u} n), Y))
    (h : f.Homotopic g) :
    (Attachment (diskInclusion n) f : Type u) ≃ₕ
      (Attachment (diskInclusion n) g : Type u) := by
  let r : C(I × (Σ _ : J, Disk.{u} n), I × (Σ _ : J, Disk.{u} n)) :=
    byCell fun i => ((ContinuousMap.id I).prodMap (ContinuousMap.sigmaMk i)).comp
      (diskRetraction n)
  have r_apply (t : I) (i : J) (x : Disk.{u} n) :
      r (t, ⟨i, x⟩) = ((diskRetraction n (t, x)).1, ⟨i, (diskRetraction n (t, x)).2⟩) := rfl
  refine attachCongr (diskInclusion n) f g h.some r ?_ ?_ ?_ ?_
  · rintro ⟨i, x⟩
    rw [r_apply, diskRetraction_bottom x]
  · rintro t ⟨i, a⟩
    change r (t, ⟨i, diskBoundary n a⟩) = (t, ⟨i, diskBoundary n a⟩)
    rw [r_apply, diskRetraction_side t a]
  · rintro ⟨t, i, x⟩
    rw [r_apply]
    rcases diskRetraction_range (t, x) with ht | ⟨a, ha⟩
    · exact Or.inl ht
    · exact Or.inr ⟨⟨i, a⟩, by rw [ha]; rfl⟩
  · intro W _ b k agrees
    have extensions (i : J) :
        ∃ F : C(I × Disk.{u} n, W), (∀ x, F (0, x) = b ⟨i, x⟩) ∧
          ∀ t a, F (t, diskBoundary n a) = k (t, ⟨i, a⟩) :=
      diskExtension (b.comp (ContinuousMap.sigmaMk (X := fun _ : J => Disk.{u} n) i))
        (k.comp ((ContinuousMap.id I).prodMap
          (ContinuousMap.sigmaMk (X := fun _ : J => Sphere.{u} n) i)))
        (fun a => agrees ⟨i, a⟩)
    refine ⟨byCell (fun i => (extensions i).choose), ?_, ?_⟩
    · rintro ⟨i, x⟩
      exact (extensions i).choose_spec.1 x
    · rintro t ⟨i, a⟩
      exact (extensions i).choose_spec.2 t a

end Disk

end D5.S3.Geometry.Gluing.FiniteAttachmentHomotopy

/--
info: 'D5.S3.Geometry.Gluing.FiniteAttachmentHomotopy.simplicialSpokeCollapse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms D5.S3.Geometry.Gluing.FiniteAttachmentHomotopy.simplicialSpokeCollapse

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
