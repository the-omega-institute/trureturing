/- GID: D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy
   generality: G
   mirror-B: D5/B/S3/Geometry/Gluing/FiniteAttachmentHomotopy
   mirror-E: none(waiver:finite-attachment-homotopy)
   anchors: [mathlib/module/Mathlib.Topology.Category.TopCat.Limits.Basic]
   utility: none
   digest: Homotopy invariance of attachments via the two ends of a cylinder pushout. -/

import D5.S3.Geometry.FiniteSubcomplexCylinder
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

end Simplicial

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
